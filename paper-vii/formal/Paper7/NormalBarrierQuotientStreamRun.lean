import Paper7.NormalBarrierQuotientStreamWorker

/-! A single standard binary input evolves through n small state files.
The result contains all n samples, in order. The fixed ordinary machine
charges a linear number of calls and one final linear output rewind. -/
namespace Paper7.NormalBarrier.QuotientRecovery.Collection.Stream
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl NativeDfsControl.Exchange

def bytes (n : ℕ) (a : ℕ → Bool) := (List.range n).map fun j => a (j+1)
def payload (n : ℕ) (a : ℕ → Bool) (state : ℕ → Bits) (j : ℕ) := a j :: decide (j=n) :: state j
theorem bytes_next (n : ℕ) (a : ℕ → Bool) : bytes (n+1) a = bytes n a++[a (n+1)] := by
  simp [bytes,List.range_succ]
theorem bytes_len (n : ℕ) (a : ℕ → Bool) : (bytes n a).length = n := by simp [bytes]

theorem run_all (D : Decider) (o : Fin D.k) (n L T W : ℕ) (a : ℕ → Bool) (s : ℕ → Bits)
    (pos : 0<n) (sizes : ∀ j ≤ n, (payload n a s j).length ≤ L)
    (local_ : ∀ j < n, ∃ u ≤ T, FileCall.Returns D o (Fields.word (true::payload n a s j))
      (Fields.word (true::payload n a s (j+1))) u W) :
    let P := n*(116*(L+1)+28*T+10)+n+2
    ∃ t ≤ P, FileCall.Returns (decider D o) (export_ D o)
      (Fields.word (Controller.source true (payload n a s 0))) (Fields.word (bytes n a)) t P := by
  cases n with
  | zero => omega
  | succ n =>
    let m := worker D o
    let N := n+1
    let box := payload N a s
    let tape := fun j => Controller.source true (box j)
    let output := fun j => bytes j a
    let file := fun j => at_ m 0 m.entry_ (tape j) 0 (output j) (output j).length
    let each := 116*(L+1)+28*T+10
    have sample_ (j : ℕ) (live : j<N) :
        ∃ u ≤ each-5, Walk m (file j) (at_ m 5 m.entry_ (tape (j+1)) 5 (output (j+1)) (output (j+1)).length) u := by
      obtain ⟨t,lt,localCall⟩ := local_ j live
      obtain ⟨v,lv,r,ran,halt⟩ := invoke D o (box j) (box (j+1)) t W localCall (output j)
      have recorded := collect m r (a (j+1)) (decide (j+1=N)) (s (j+1)) (output j) halt
      have wall := (Controller.charge (box j) (box (j+1)) t L (sizes j (by omega)) (sizes (j+1) (by omega)))
      refine ⟨v+5,by dsimp only [each]; omega,?_⟩
      have path := then_ ran recorded
      change Walk m (file j) (at_ m 5 m.entry_ (tape (j+1)) 5 (bytes (j+1) a) (bytes (j+1) a).length) _
      rw [bytes_next]; exact path
    have prefix_ (j : ℕ) (live : j<N) : ∃ t ≤ j*each, Walk m (file 0) (file j) t := by
      induction j with
      | zero => exact ⟨0,by simp,rfl⟩
      | succ j ih =>
        obtain ⟨u,le,prev⟩ := ih (by omega)
        obtain ⟨v,lt,got⟩ := sample_ j (by omega)
        have no : decide (j+1=N) = false := decide_eq_false (Nat.ne_of_lt live)
        have back : Walk m (at_ m 5 m.entry_ (tape (j+1)) 5 (output (j+1)) (output (j+1)).length) (file (j+1)) 5 := by
          change Walk m (at_ m 5 m.entry_ (record_ _ (decide (j+1=N)) _) 5 _ _) (at_ m 0 m.entry_ (record_ _ (decide (j+1=N)) _) 0 _ _) 5
          rw [no]; exact again m _ _ _
        exact ⟨u+(v+5),by rw [Nat.succ_mul]; dsimp only [each] at *; omega,then_ prev (then_ got back)⟩
    obtain ⟨u,cu,pre⟩ := prefix_ n (Nat.lt_succ_self n)
    obtain ⟨v,cv,got⟩ := sample_ n (Nat.lt_succ_self n)
    let exit_ := at_ m 11 m.entry_ (tape N) 5 (output N) 0
    have close : Walk m (at_ m 5 m.entry_ (tape N) 5 (output N) (output N).length) exit_ ((output N).length+2) := by
      change Walk m (at_ m 5 m.entry_ (record_ _ (decide (N=N)) _) 5 _ _) (at_ m 11 m.entry_ (record_ _ (decide (N=N)) _) 5 _ _) _
      rw [decide_eq_true (Eq.refl N)]; exact finish m _ _ _
    let t := u+(v+((output N).length+2))
    have finish_ : run (decider D o).machine ((decider D o).initial (Fields.word (tape 0))) t = exit_ := by
      rw [initial]; exact then_ pre (then_ got close)
    have bound : t ≤ N*each+N+2 := by
      dsimp only [t,output]; rw [bytes_len]
      change u+(v+(N+2)) ≤ (n+1)*each+N+2
      rw [Nat.succ_mul]; omega
    have ret := FileCall.from_clock (decider D o) (export_ D o) (Fields.word (tape 0)) (Fields.word (output N)) t (by
      dsimp only; rw [finish_]
      refine ⟨?_,?_,?_⟩
      · change WalshTape.Repeat.fetch (machine m) exit_ = none
        rw [show exit_ = frame 11 (localFile m m.entry_ (tape N) 5) 0 (stream (output N)) from rfl,command]; rfl
      · change (frame 11 (localFile m m.entry_ (tape N) 5) 0 (stream (output N))).head (Fin.last m.k) = 0
        simp only [frame,Fin.snoc_last]
      · intro z b
        change (frame 11 (localFile m m.entry_ (tape N) 5) 0 (stream (output N))).tape (Fin.last m.k) z b = _
        simp only [frame,Fin.snoc_last]; exact output_cells _ _ _)
    exact ⟨t,bound,Files.space_mono ret bound⟩

end Paper7.NormalBarrier.QuotientRecovery.Collection.Stream

#print axioms Paper7.NormalBarrier.QuotientRecovery.Collection.Stream.run_all
