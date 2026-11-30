import PhysicalDensityDispatch

set_option autoImplicit false
namespace SharpETH.Ordinary
open Paper7
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

/-- Handle n < 20 by the tested clause routine. Above the two
exceptional sizes the decision is exactly the manuscript density gate. -/
def totalSparse (n m : Nat) : Bool := if n < 20 then true else officialSparse n m

theorem print_total_density_tag {α : Type} (src : α → Word) (n m : α → Nat)
    (readN : Prints src (fun i => tally (n i)))
    (readM : Prints src (fun i => tally (m i))) :
    Prints src (fun i => totalSparse (n i) (m i) :: src i) := by
  let low : α → Word := fun i => [decide (n i < 20)]
  have cmp : Prints src low := by
    apply ((readN.both (constant src (tally 20))).then_ (lessThan (fun i => tally (n i)) (fun _ => tally 20))).congr
    intro i
    simp [low,tally]
  have sentinel : Prints src (fun i => if n i < 20 then [true] else []) := by
    apply (cmp.then_ (substitute low (fun b => if b then [true] else []))).congr
    intro i
    simp [low]
  have safe : Prints src (fun i => tally (max 20 (n i))) := by
    apply (sentinel.ifEmpty readN (constant src (tally 20))).congr
    intro i
    by_cases h : n i < 20
    · simp [h, max_eq_left h.le]
    · simp [h, max_eq_right (Nat.le_of_not_gt h)]
  have regular : Prints src (fun i => officialSparse (max 20 (n i)) (m i) :: src i) :=
    print_density_tag src _ m (fun i => (show (2 : Nat) ≤ 20 by decide).trans (le_max_left 20 (n i))) safe readM
  apply (sentinel.ifEmpty regular ((constant src [true]).append (copy src))).congr
  intro i
  by_cases h : n i < 20
  · simp [h,totalSparse]
  · simp [h,totalSparse,max_eq_right (Nat.le_of_not_gt h)]

theorem total_selected_run {α : Type} (src : α → Word) (n m : α → Nat)
    (readN : Prints src (fun i => tally (n i)))
    (readM : Prints src (fun i => tally (m i))) (sparse dense : Routine) :
    ∃ Z : Routine, ∃ A a B b : Nat, ∀ i (y : Word) (t W : Nat),
      (if totalSparse (n i) (m i) then sparse else dense).takes (src i) y t W →
      let P := A*((src i).length+1)^a
      let Q := B*((src i).length+1)^b
      ∃ u ≤ P+1+Q+t, Z.takes (src i) y u (max P (Q+W)) := by
  obtain ⟨R,B,b,select⟩ := marked dense sparse
  obtain ⟨D,d,A,a,prepare⟩ := forward (print_total_density_tag src n m readN readM) R.device R.out
  refine ⟨⟨D,d⟩,A,a,B,b,?_⟩
  intro i y t W h
  dsimp only
  obtain ⟨q,hq,run⟩ := select _ _ _ _ _ h
  obtain ⟨u,hu,done⟩ := prepare i (Fields.word y) q _ run
  exact ⟨u,by omega,done⟩

#print axioms print_total_density_tag
#print axioms total_selected_run
end SharpETH.Ordinary



