import Paper7.CircuitBlocksSparseCSPOriginal
import Paper7.RegionTableAddress
/-! Private occurrence records and signed clauses on the shared/public width.
Each block owns its original private assignment. A full assignment has exactly
one public part and one private assignment per block. -/
noncomputable section
namespace Paper7.RegionHierarchy.Square
open CircuitBlocks.SparseCSP NativeDfsControl.Files
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def publicWidth (b:ℕ):=Nat.clog 2 (b+1)
def width (b:ℕ):=b*b+publicWidth b

structure Block (b:ℕ) where
  clauses:ℕ
  I:ℕ
  name:Fin I→Fin b
  clause:Fin I→Fin clauses
  sign:Fin I→Bool
  shared:Fin clauses→Bool→Fin (publicWidth b)→Bool

def Block.shape (q:Block b):Shape:=⟨b,q.clauses,q.I,q.name,q.clause⟩
def Block.privateSigns (q:Block b) (j:Fin q.clauses):Word:=(q.shape.occurrences j).map q.sign
def Block.mask (q:Block b) (j:Fin q.clauses) (s:Bool):Word:=
  ((q.privateSigns j).map (fun v=>decide (v=s)))++List.ofFn (q.shared j s)

def satRow (values positive negative:Word):Bool:=decide (∃i:Fin values.length,
  (values[i.val]=true ∧ positive[i.val]?.getD false=true) ∨
  (values[i.val]=false ∧ negative[i.val]?.getD false=true))

def Block.eval (q:Block b) (Y:Fin (publicWidth b)→Bool) (j:Fin q.clauses) (xs:Word):Bool:=
  satRow (xs++List.ofFn Y) (q.mask j true) (q.mask j false)

structure Instance where
  b:ℕ
  block:Fin b→Block b

abbrev Instance.Shared (s:Instance):=Fin (publicWidth s.b)→Bool
abbrev Instance.Private (s:Instance):=Fin s.b→Bool
abbrev Instance.Assignment (s:Instance):=s.Shared×(Fin s.b→s.Private)
def Instance.accepts (s:Instance) (a:s.Assignment):Prop:=
  ∀i,(s.block i).shape.valid ((s.block i).eval a.1) (a.2 i)
def Instance.count (s:Instance):=Nat.card {a:s.Assignment//s.accepts a}
def Instance.entry (s:Instance) (y:s.Shared) (i:Fin s.b):=(s.block i).shape.count ((s.block i).eval y)

theorem mask_size (q:Block b) (j:Fin q.clauses) (s:Bool):
    (q.mask j s).length=(q.shape.scope j).length+publicWidth b:=by
  simp [Block.mask,Block.privateSigns,Shape.scope]

theorem slice (s:Instance):s.count=∑y:s.Shared,∏i:Fin s.b,s.entry y i:=by
  classical
  let W:=fun (y:s.Shared) (i:Fin s.b)=>{v:s.Private//(s.block i).shape.valid ((s.block i).eval y) v}
  let E:{a:s.Assignment//s.accepts a}≃(Σy:s.Shared,∀i:Fin s.b,W y i):=
    {toFun:=fun a=>⟨a.val.1,fun i=>⟨a.val.2 i,a.property i⟩⟩
     invFun:=fun a=>⟨(a.1,fun i=>(a.2 i).val),fun i=>(a.2 i).property⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}
  rw [Instance.count,Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [Fintype.card_pi,Instance.entry,Shape.count,Nat.card_eq_fintype_card,W]
  apply Finset.sum_congr rfl;intro y _;apply Finset.prod_congr rfl;intro i _;exact Fintype.card_congr (Equiv.refl _)

theorem assignments (s:Instance):Nat.card s.Assignment=2^width s.b:=by
  classical
  simp [Instance.Assignment,Instance.Shared,Instance.Private,Nat.card_eq_fintype_card,width,pow_add,pow_mul,Nat.mul_comm]

theorem count_bound (s:Instance):s.count<2^(width s.b+1):=by
  classical
  have bound:=Fintype.card_le_of_injective (fun a:{a:s.Assignment//s.accepts a}=>a.val) Subtype.val_injective
  change Nat.card {a:s.Assignment//s.accepts a}<_ 
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,assignments] at bound
  rw [pow_succ];have:=Nat.two_pow_pos (width s.b);omega

theorem width_le (b:ℕ):publicWidth b≤b:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr Nat.lt_two_pow_self
theorem public_count (b:ℕ):2^publicWidth b≤2*(b+1):=by
  have small:publicWidth b≤b.size:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr (Nat.lt_size_self b)
  exact (Nat.pow_le_pow_right (by decide) small).trans (Tables.public_room b)

end Paper7.RegionHierarchy.Square
#print axioms Paper7.RegionHierarchy.Square.slice
#print axioms Paper7.RegionHierarchy.Square.assignments
