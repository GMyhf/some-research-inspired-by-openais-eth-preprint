import SharpFlowerWinnerCode

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask choose)

structure WinnerBranch (k : ℕ) where
  x : ScanInput k
  fuel : ℕ

namespace WinnerBranch
variable {k : ℕ}
def input (a : WinnerBranch k) : Word := pair (tally a.fuel) (a.x.state a.x.limit)
def incumbent (a : WinnerBranch k) := a.x.incumbent a.x.limit
def digits (a : WinnerBranch k) : WinnerCode := ⟨a.incumbent.1,a.x.cap,a.x.cap_pos⟩
def hearth (a : WinnerBranch k) : HeartRequest := ⟨a.digits.code,a.x.n⟩
def branch (a : WinnerBranch k) : Prop := 0<a.fuel ∧ a.incumbent.2<(k+1)*(k+1)
instance (a : WinnerBranch k) : Decidable a.branch := inferInstanceAs (Decidable (_ ∧ _))
def report (a : WinnerBranch k) : Word :=
  if a.branch then pair [true]
    (pair (tally (a.fuel-1))
      (pair (bits (heart k a.hearth))
        (pair (tally a.digits.target) a.x.body)))
  else pair [false] []

theorem branch_sound (a : WinnerBranch k) (h : a.branch) :
    a.incumbent.1<a.x.limit ∧ a.digits.target≤k ∧ a.digits.code<a.x.cap ∧
      a.x.cost a.incumbent.1=a.incumbent.2 ∧ a.fuel-1<a.fuel := by
  have c := (actual_winner_semantics a.x).2 h.2
  refine ⟨c.1,?_,Nat.mod_lt _ a.x.cap_pos,c.2.1,by have := h.1; omega⟩
  exact Nat.le_of_not_gt (mt (a.x.width a.incumbent.1).mp (Nat.not_le_of_lt c.1))

/-- From the actual counted-scan terminal state and positive-fuel field,
produce the exact selected-heart and target branch request. A retained
sentinel or fuel exhaustion produces a false tag and no branch request. -/
theorem actual_branch_request (k : ℕ) :
    Prints (input (k:=k)) report := by
  let src := input (k:=k)
  have fuel : Prints src (fun a=>tally a.fuel) := fst_ _ _
  have st : Prints src (fun a=>a.x.state a.x.limit) := snd_ _ _
  have pos : Prints src (fun a=>(a.x.coord a.x.limit).input) := st.first
  have old : Prints src (fun a=>a.x.winner a.x.limit) := st.second
  have cap : Prints src (fun a=>tally a.x.cap) := pos.second.second.first
  have body : Prints src (fun a=>a.x.body) := pos.second.second.second
  have n : Prints src (fun a=>tally a.x.n) := body.first
  have q := (old.first.both cap).then_ (actual_winner_digits.reindex WinnerBranch.digits)
  have hr := (q.second.both n).then_ ((actual_heart_mask k).reindex WinnerBranch.hearth)
  have less : Prints src (fun a=>[decide (a.incumbent.2<(k+1)*(k+1))]) := by
    apply ((old.second.both (constant src (tally ((k+1)*(k+1))))).then_ (lessThan _ _)).congr
    intro a
    simp [tally,incumbent]
  have yes : Prints src (fun a=>[decide a.branch]) := by
    apply (fuel.ifEmpty (constant src [false]) less).congr
    intro a
    by_cases h:0<a.fuel
    · simp [branch,tally,h,h.ne']
    · simp [branch,tally,Nat.eq_zero_of_not_pos h]
  let ns := fun a : WinnerBranch k => fun _ : Fin 1 => a.fuel
  have child : Prints src (fun a=>tally (a.fuel-1)) := by
    apply (Files.term src (by decide : 1≤252) ns (fun _=>fuel)
      ((Term.var 0).minus (.constant 1))).congr
    intro a
    rfl
  apply (choose yes ((constant src [true]).both (child.both (hr.both (q.first.both body))))
    (constant src (pair [false] []))).congr
  intro a
  by_cases b:a.branch <;> simp [report,b]

def source (a : WinnerBranch k) : Word := pair (tally a.fuel) a.x.body

/-- Paid ordinary evaluation of a serialized nonempty row list through
the complete ranked scan and selected request report. -/
theorem actual_from_ranked_rows (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C c A a K e : ℕ,
      ∃ T W : ScanInput k→ℕ→ℕ, ∀ y : WinnerBranch k, 0<y.fuel →
        let P := C*(y.source.length+(y.x.state y.x.limit).length+1)^c
        let prep := A*(y.x.body.length+1)^a
        let fixed := K*((y.x.state 0).length+(y.x.state y.x.limit).length+1)^e
        ∃ t≤P+prep+1+fixed+Paper7.NativeDfsControl.Exchange.Controller.spent y.x.state (T y.x) y.x.limit,
          FileCall.Returns Z o (Fields.word y.source) (Fields.word y.report) t
            (P+max prep (max fixed (Paper7.NativeDfsControl.Exchange.Controller.spaceAt
              y.x.state (W y.x) y.x.limit))) := by
  have recv : Prints (fun y : WinnerBranch k=>pair (y.x.state y.x.limit) y.source) (input (k:=k)) := by
    have left : Prints (fun y : WinnerBranch k=>pair (y.x.state y.x.limit) y.source)
        (fun y=>y.x.state y.x.limit) := fst_ _ _
    have right : Prints (fun y : WinnerBranch k=>pair (y.x.state y.x.limit) y.source)
        (fun y=>y.source) := snd_ _ _
    exact right.first.both left
  obtain ⟨D,d,A,a,K,e,T,W,go⟩ := actual_from_rows k
  obtain ⟨Z,o,C,c,run_⟩ := callback (snd_ (fun y : WinnerBranch k=>tally y.fuel) (fun y=>y.x.body))
    (recv.then_ (actual_branch_request k)) D d
  refine ⟨Z,o,C,c,A,a,K,e,T,W,?_⟩
  intro y _
  obtain ⟨t,ht,ret⟩ := go y.x
  obtain ⟨u,hu,dst⟩ := run_ y t _ ret
  exact ⟨u,by dsimp only [source]; omega,dst⟩

end WinnerBranch
#print axioms WinnerBranch.actual_from_ranked_rows
#print axioms WinnerBranch.actual_branch_request
end ETHSharpOuter.SparseDfs.Flower




