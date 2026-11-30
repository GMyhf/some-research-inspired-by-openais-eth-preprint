import PhysicalGreedyFixedRounds

namespace ETHSharpOuter.PhysicalGreedy.Rounds
open Paper7 Paper7.NativeDfsControl ETHSharpOuter.PhysicalGreedy
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)

def emitAccepted (rw limit top : ℕ) (scores : ℕ → ℕ → ℕ) : ℕ → Word
  | 0 => []
  | j+1 => pair (mask rw (bestAfter (scores j) top limit).1) (emitAccepted rw limit top scores j)

def configured (n rw cw limit top : ℕ) (cnf basis : Word) (scores : ℕ → ℕ → ℕ) (j : ℕ) : Frame :=
  ⟨tally (3*n-j),mask rw 0,mask cw top,mask rw limit,cnf,basis,emitAccepted rw limit top scores j⟩

private theorem tagged_len (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem history_length (rw limit top : ℕ) (scores : ℕ → ℕ → ℕ) (j : ℕ) :
    (emitAccepted rw limit top scores j).length = j*(2*rw+1) := by
  induction j with
  | zero => simp only [emitAccepted,List.length_nil,zero_mul]
  | succ j ih =>
    rw [emitAccepted,tagged_len,size,ih,Nat.succ_mul j (2*rw+1)]
    omega

theorem retained_frame_size (n rw cw limit top : ℕ) (cnf basis : Word) (score : ℕ → ℕ → ℕ)
    (j : ℕ) (hj : j≤3*n) :
    (configured n rw cw limit top cnf basis score j).encode.length ≤
      6*n + 4*rw + 2*cw + 2*cnf.length + basis.length + 6 + (3*n)*(2*rw+1) + 
      (4*rw + 2*cw + 2*cnf.length + basis.length+6) := by
  have prod := Nat.mul_le_mul_right (2*rw+1) hj
  simp only [configured,Frame.encode,Frame.stable,tagged_len,size,tally,List.length_replicate,history_length]
  omega
set_option maxHeartbeats 1000000 in
/-- All 3n rounds are executed on one ordinary machine, using only the
current accepted stack. The only callback is the actual compact score kernel. -/
theorem scored_rounds (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a B b C c K k : ℕ,
    ∀ (n rw cw limit top : ℕ) (cnf basis : Word) (score T W : ℕ → ℕ → ℕ),
    0<n → 0<limit → limit<2^rw → top<2^cw → (∀ j<3*n,∀ i<limit,score j i<2^cw) →
    (∀ j<3*n,∀ i<limit,
      FileCall.Returns D d
        (Fields.word (render rw cw limit (configured n rw cw limit top cnf basis score j).body (score j) top i).request)
        (Fields.word (mask cw (score j i))) (T j i) (W j i)) →
    let xs := configured n rw cw limit top cnf basis score
    let bank := fun j => render rw cw limit (xs j).body (score j) top limit
    let S := fun j i => (render rw cw limit (xs j).body (score j) top i).encode
    let p := fun j i => A*((false::S j i).length+cw+1)^a
    let r := fun j => B*((S j 0).length+(S j limit).length+1)^b
    let ticks := fun j => r j + spent (S j) (fun i=>p j i+T j i) limit
    let rooms := fun j => max (r j) (spaceAt (S j) (fun i=>p j i+W j i) limit)
    let states := fun j => (xs j).encode
    let frame_ := fun j => C*((false::states j).length+(bank j).encode.length+1)^c
    let boot := K*((states 0).length+(states (3*n)).length+1)^k
    ∃ u ≤ boot + spent states (fun j=>frame_ j+ticks j) (3*n),
      FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (states (3*n))) u
        (max boot (spaceAt states (fun j=>frame_ j+rooms j) (3*n))) := by
  obtain ⟨I,i,A,a,B,b,inner⟩ := actual_ranked_loop D d
  obtain ⟨Z,o,C,c,K,k,outer⟩ := fixed_rounds I i
  refine ⟨Z,o,A,a,B,b,C,c,K,k,?_⟩
  intro n rw cw limit top cnf basis score T W hn hp fit cap small ready
  let xs := configured n rw cw limit top cnf basis score
  let bank := fun j => render rw cw limit (xs j).body (score j) top limit
  let S := fun j i => (render rw cw limit (xs j).body (score j) top i).encode
  let p := fun j i => A*((false::S j i).length+cw+1)^a
  let r := fun j => B*((S j 0).length+(S j limit).length+1)^b
  let ticks := fun j => r j + spent (S j) (fun i=>p j i+T j i) limit
  let rooms := fun j => max (r j) (spaceAt (S j) (fun i=>p j i+W j i) limit)
  have per (j : ℕ) (hj : j<3*n) : ∃ u≤ticks j,
      FileCall.Returns I i (Fields.word (xs j).seed.encode) (Fields.word (bank j).encode) u (rooms j) :=
    inner rw cw limit top (xs j).body (score j) (T j) (W j) hp fit cap (small j hj) (ready j hj)
  classical
  let t (j : ℕ) := if h : j<3*n then (per j h).choose else 0
  have calls (j : ℕ) (hj : j<3*n) : FileCall.Returns I i
      (Fields.word (xs j).seed.encode) (Fields.word (bank j).encode) (t j) (rooms j) := by
    simpa only [t,dif_pos hj] using (per j hj).choose_spec.2
  have exact_ (j : ℕ) (hj : j<3*n) : xs (j+1) =
      { xs j with fuel := tally (3*n-(j+1)), accepted := pair (bank j).incumbentRank (xs j).accepted } := rfl
  obtain ⟨u,hu,ret⟩ := outer n xs bank t rooms hn (fun _ _=>rfl) exact_ calls
  refine ⟨u,hu.trans (Nat.add_le_add_left (spent_mono _ ?_) _),ret⟩
  intro j hj
  have q : t j ≤ ticks j := by simpa only [t,dif_pos hj] using (per j hj).choose_spec.1
  apply Nat.add_le_add_left q

#print axioms scored_rounds
end ETHSharpOuter.PhysicalGreedy.Rounds


