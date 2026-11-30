import Paper7.BackdoorPhysicalOccurrence

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Logic
open CircuitBlocks.Boundary CircuitBlocks.Boundary.Source CircuitBlocks.Boundary.BlockEntry
open NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand

/-- Each proposition denotes the reading of an actual bounded, uniform gate program. -/
def Test (f:Formula k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) (P:Prop):Prop:=
  f.safe v D ∧ (f.value v m=true ↔ P)

theorem Test.congr {f:Formula k} {P Q:Prop} (h:Test f v m D P) (e:P↔Q):Test f v m D Q:=⟨h.1,h.2.trans e⟩
theorem Test.of_bit {f:Formula k} {b:Bool} (h:f.Yields v m D b):Test f v m D (b=true):=⟨h.1,by rw [h.2]⟩
theorem Test.bit {f:Formula k} {P:Prop} {b:Bool} (h:Test f v m D P) (e:b=true↔P):f.Yields v m D b:=⟨h.1,Bool.eq_iff_iff.mpr (h.2.trans e.symm)⟩

def both (f g:Formula k):Formula k:=binary (· && ·) f g
def either (f g:Formula k):Formula k:=binary (· || ·) f g
def negative (f:Formula k):Formula k:=Formula.same false f

theorem Test.both {f g:Formula k} {P Q:Prop} (a:Test f v m D P) (b:Test g v m D Q):Test (both f g) v m D (P∧Q):=by
  refine ⟨⟨a.1,b.1⟩,?_⟩;rw [Logic.both,binary_value,Bool.and_eq_true,a.2,b.2]
theorem Test.either {f g:Formula k} {P Q:Prop} (a:Test f v m D P) (b:Test g v m D Q):Test (either f g) v m D (P∨Q):=by
  refine ⟨⟨a.1,b.1⟩,?_⟩;rw [Logic.either,binary_value,Bool.or_eq_true,a.2,b.2]
theorem Test.negative {f:Formula k} {P:Prop} (a:Test f v m D P):Test (negative f) v m D (¬P):=by
  refine ⟨ResidueVerdict.same_safe _ _ _ _ a.1,?_⟩;rw [Logic.negative,same_value,decide_eq_true_eq,Bool.eq_false_iff];exact not_congr a.2
theorem Test.eq (x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ):Test (eqBit x y) v m D (x.eval v=y.eval v):=
  (of_bit (equality ..)).congr decide_eq_true_iff

def less (x y:Term k):Formula k:=whenLT x y (.fixed true) (.fixed false)
theorem Test.lt (x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ):Test (less x y) v m D (x.eval v<y.eval v):=by
  have z:=of_bit (lift_lt x y _ _ (fixed_yields true v m D) (fixed_yields false v m D))
  exact z.congr (by by_cases h:x.eval v<y.eval v <;>simp [h])
theorem Test.anyFin (N:Term k) (f:Formula (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (D:ℕ) {n:ℕ} {P:Fin n→Prop}
    (sz:N.eval v=n) (body:∀i:Fin n,Test f (extend v i.val) m D (P i)):Test (.any N f) v m D (∃i,P i):=by
  refine ⟨(any_safe ..).mpr (fun i hi=>(body ⟨i,hi.trans_eq sz⟩).1),?_⟩
  rw [any_value,List.any_eq_true];constructor
  · rintro ⟨j,mem,on_⟩;let i:Fin n:=⟨j,(List.mem_range.mp mem).trans_eq sz⟩;exact ⟨i,(body i).2.mp on_⟩
  · rintro ⟨i,h⟩;exact ⟨i.val,List.mem_range.mpr (i.isLt.trans_eq sz.symm),(body i).2.mpr h⟩

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Logic
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Logic.Test.anyFin
