import T2HighBranchExponent
import Paper7.NativePublicNumberFiles

set_option autoImplicit false
noncomputable section
namespace SharpETH.Ordinary
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.File
open Paper7.PermissionBarePhysicalField Paper7.PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Interpreter Public

private def square {k : Nat} (t : Term k) : Term k := t.times t

private theorem square_value {k : Nat} (t : Term k) (v : Fin k → Nat) :
    (square t).eval v = (t.eval v)^2 := by
  simp only [square,Term.times_value,pow_two]

private def rootField : Field 1 :=
  ⟨(Term.var 0).plus (.constant 1),
    .and (.not (.pure_ (less (square index) (Term.var 0).up)))
      (.or (.pure_ (.eq index (.constant 0)))
        (.pure_ (less (square (index.minus (.constant 1))) (Term.var 0).up)))⟩

private theorem root_exact (n : Nat) (m : Int → Bool) (c : Nat) :
    Exact rootField (![n]) m c (highRoot n) := by
  refine ⟨?_,?_⟩
  · have h : highRoot n ≤ n := by
      by_cases h : n=0
      · simp [h,highRoot]
      · have b := Nat.sqrt_le_self (n-1)
        simp only [highRoot,if_neg h]
        omega
    simpa [rootField,Term.plus,Term.eval,Bin.eval] using Nat.lt_succ_of_le h
  · intro j
    change ((¬ (less (square index) (Term.var 0).up).holds (extend (![n]) j)) ∧
      (index.eval (extend (![n]) j) = 0 ∨
        (less (square (index.minus (.constant 1))) (Term.var 0).up).holds
          (extend (![n]) j))) ↔ j = highRoot n
    simp only [less_,square_value,Term.lifted,Term.minus,Term.eval,Bin.eval,index_value]
    change ((¬ j^2<n) ∧ (j=0 ∨ (j-1)^2<n)) ↔ j=highRoot n
    rw [Nat.not_lt]
    constructor
    · rintro ⟨hj,hz|hp⟩
      · subst j
        have q : n=0 := by simpa using hj
        simp [highRoot,q]
      · have lo := highRoot_least _ _ hj
        have hi : j-1 < highRoot n := by
          by_contra! bad
          have sq := (highRoot_square n).trans (Nat.pow_le_pow_left bad 2)
          exact (not_le_of_gt hp) sq
        omega
    · rintro rfl
      refine ⟨highRoot_square n,?_⟩
      by_cases hn : n=0
      · exact Or.inl (by simp [highRoot,hn])
      · right
        simp only [highRoot,if_neg hn,Nat.add_sub_cancel]
        have b := Nat.sqrt_le' (n-1)
        omega

/-- The actual machine measures the unary input then returns the least
integer whose square covers it, with polynomial measured resource law. -/
theorem highRoot_from {α : Type} (src : α → Word) (n : α → Nat)
    (readN : Prints src (fun q => tally (n q))) :
    Prints src (fun q => tally (highRoot (n q))) := by
  have fields (j : Fin 1) : Prints src (fun q => tally ((![n q] : Fin 1 → Nat) j)) := by
    fin_cases j
    exact readN
  have g := NativePublicNumbers.measured (by decide : 1 ≤ 252)
    (fun q => ![n q]) .empty rootField (.constant 0) (fun q => highRoot (n q))
    (fun q => root_exact (n q) _ _)
  exact (frame src (by decide : 1 ≤ 252) (fun q => ![n q]) (fun _ => [])
    fields (constant src [])).then_ g

theorem highScale_from {α : Type} (src : α → Word) (n : α → Nat)
    (pos : ∀ q, 0 < n q) (readN : Prints src (fun q => tally (n q))) :
    Prints src (fun q => tally (highRoot (Nat.clog 2 (n q)))) :=
  highRoot_from src (fun q => Nat.clog 2 (n q))
    (NativePublicNumbers.logarithm_from _ _ pos readN)

#print axioms highRoot_from
#print axioms highScale_from
end SharpETH.Ordinary

