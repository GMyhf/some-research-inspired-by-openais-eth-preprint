import Paper7.CircuitBlocksSparseCSPPins
import Mathlib.Algebra.BigOperators.Fin

/-! Original local calls take their complete ordered scopes. Distinct occurrences
reuse the same input pin. The isolated owner of each unused variable has the
integer scalar two, so their product restores all missing assignments. -/
noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.Source Boundary.Deployment
open scoped BigOperators
attribute [local instance] Classical.propDecidable
abbrev Predicates (x : Shape) := Fin x.v → List Bool → Bool

def Shape.pin (x : Shape) (j : Fin x.v) (i : {i // i∈x.scope j}) : x.tree.incidence (x.predicateBlock j) := by
  have hit := (mem_scope x j i.val).mp i.property
  let n : x.UsedName := ⟨i.val,let ⟨r,e,_⟩:=hit; ⟨r,e⟩⟩
  have on_ := (on_port x n (x.predicateBlock j)).mpr (Or.inr ⟨j,hit,rfl⟩)
  let p : ActivePair x.owners x.program := ⟨(.inl i.val,x.predicateBlock j),on_⟩
  let back := (Equiv.ofBijective _ (pairs_bijective x.owners x.program)).symm p
  have eq : asPair x.owners x.program back=p := (Equiv.ofBijective _ (pairs_bijective x.owners x.program)).apply_symm_apply _
  exact ⟨back,congrArg (fun a : ActivePair x.owners x.program => a.val.2) eq⟩

theorem pin_signal (x : Shape) (j : Fin x.v) (i : {i // i∈x.scope j}) :
    signal x.owners x.program (x.pin j i).val.1=.inl i.val := by
  have eq := (Equiv.ofBijective _ (pairs_bijective x.owners x.program)).apply_symm_apply
    (⟨(.inl i.val,x.predicateBlock j),by
      have hit := (mem_scope x j i.val).mp i.property
      exact (on_port x ⟨i.val,let ⟨r,e,_⟩:=hit; ⟨r,e⟩⟩ _).mpr (Or.inr ⟨j,hit,rfl⟩)⟩ : ActivePair x.owners x.program)
  exact congrArg (fun a : ActivePair x.owners x.program => a.val.1) eq

def Shape.ordered (x : Shape) (j : Fin x.v) (Y : x.tree.incidence (x.predicateBlock j)→Bool) : List Bool :=
  (x.scope j).attach.map (fun i => Y (x.pin j i))

def Shape.valid (x : Shape) (f : Predicates x) (a : Fin x.w→Bool) : Prop := ∀j,f j ((x.scope j).map a)=true

def Shape.unused (x : Shape) := Nat.card {i : Fin x.w // ¬x.Used i}
def Shape.count (x : Shape) (f : Predicates x) := Nat.card {a : Fin x.w→Bool // x.valid f a}

def Shape.extend (x : Shape) (a : x.Port→Bool) (c : {i : Fin x.w // ¬x.Used i}→Bool) (i : Fin x.w) : Bool :=
  if h : x.Used i then a (x.port ⟨i,h⟩) else c ⟨i,h⟩

theorem ordered_copy (x : Shape) (j : Fin x.v) (a : x.Port→Bool) (c : {i : Fin x.w // ¬x.Used i}→Bool) :
    x.ordered j (fun q => a q.val.1)=(x.scope j).map (x.extend a c) := by
  rw [Shape.ordered, ←List.attach_map_val (l:=x.scope j) (f:=x.extend a c)]
  apply List.map_congr_left
  intro i _
  obtain ⟨r,e,_⟩ := (mem_scope x j i.val).mp i.property
  have used_ : x.Used i.val := ⟨r,e⟩
  rw [Shape.extend,dif_pos used_]
  exact congrArg a (signal_inj x.owners x.program ((pin_signal ..).trans (signals x ⟨i.val,used_⟩).symm))

def Shape.scalar (x : Shape) (u : Fin (x.w+1)) : ℤ :=
  Fin.lastCases 1 (fun i : Fin x.w => if x.Used i then 1 else 2) u

def Shape.table (x : Shape) (f : Predicates x) : x.tree.Table (R:=ℤ) :=
  Fin.addCases (fun j Y => ((f j (x.ordered j Y)).toNat:ℤ)) (fun u _ => x.scalar u)

def Shape.reducedValid (x : Shape) (f : Predicates x) (a : x.Port→Bool) : Prop :=
  x.valid f (x.extend a (fun _=>false))

def Shape.reduced (x : Shape) (f : Predicates x) := Nat.card {a : x.Port→Bool // x.reducedValid f a}

theorem extend_valid (x : Shape) (f : Predicates x) (a : x.Port→Bool) (c : {i : Fin x.w // ¬x.Used i}→Bool) :
    x.valid f (x.extend a c) ↔ x.reducedValid f a := by
  unfold Shape.reducedValid Shape.valid
  simp only [←ordered_copy]

theorem factor (x : Shape) (f : Predicates x) : x.count f=x.reduced f*2^x.unused := by
  classical
  let rest := {i : Fin x.w // ¬x.Used i}
  let read_ (a : Fin x.w→Bool) := fun q : x.Port => a (x.port.symm q).val
  let free (a : Fin x.w→Bool) := fun i : rest => a i.val
  have restore (a : Fin x.w→Bool) : x.extend (read_ a) (free a)=a := by
    funext i
    by_cases v : x.Used i <;> simp [Shape.extend,v,read_,free]
  let E : {z : Fin x.w→Bool // x.valid f z} ≃ ({a : x.Port→Bool // x.reducedValid f a} × (rest→Bool)) :=
    { toFun:=fun a => (⟨read_ a.val,(extend_valid x f _ (free a.val)).mp ((restore a.val).symm ▸ a.property)⟩,free a.val)
      invFun:=fun ⟨a,c⟩ => ⟨x.extend a.val c,(extend_valid x f _ _).mpr a.property⟩
      left_inv:=fun a => Subtype.ext (restore a.val)
      right_inv:=by
        rintro ⟨a,c⟩
        apply Prod.ext
        · apply Subtype.ext;funext q
          change x.extend a.val c (x.port.symm q).val=a.val q
          rw [Shape.extend,dif_pos (x.port.symm q).property,x.port.apply_symm_apply]
        · funext i
          change x.extend a.val c i.val=c i
          rw [Shape.extend,dif_neg i.property] }
  rw [Shape.count,Nat.card_congr E,Nat.card_prod,Nat.card_fun,show Nat.card Bool=2 from Nat.card_eq_fintype_card.trans Fintype.card_bool]
  rfl

theorem owner_product (x : Shape) : (∏u:Fin (x.w+1),x.scalar u)=(2:ℤ)^x.unused := by
  classical
  rw [Fin.prod_univ_castSucc]
  simp only [Shape.scalar,Fin.lastCases_castSucc,Fin.lastCases_last,mul_one]
  rw [←Fintype.prod_subtype_mul_prod_subtype (fun i => x.Used i) (fun i : Fin x.w => if x.Used i then (1:ℤ) else 2)]
  have one_ (i:x.UsedName) : (if x.Used i.val then (1:ℤ) else 2)=1 := if_pos i.property
  have two_ (i:{i : Fin x.w // ¬x.Used i}) : (if x.Used i.val then (1:ℤ) else 2)=2 := if_neg i.property
  simp only [one_,two_,Finset.prod_const,Finset.card_univ,one_pow,one_mul,Shape.unused,Nat.card_eq_fintype_card]

theorem predicate_product (x : Shape) (f : Predicates x) (a : x.Port→Bool) :
    (∏j, ((f j (x.ordered j (fun q=>a q.val.1))).toNat:ℤ)) = if x.reducedValid f a then 1 else 0 := by
  have test : x.reducedValid f a ↔ ∀ j,f j (x.ordered j (fun q=>a q.val.1))=true := by
    unfold Shape.reducedValid Shape.valid
    simp only [←ordered_copy]
  by_cases h : x.reducedValid f a
  · rw [if_pos h];apply Finset.prod_eq_one;intro j _;simp [(test.mp h) j]
  · obtain ⟨j,hj⟩ := not_forall.mp (fun all_ => h (test.mpr all_))
    rw [if_neg h];apply Finset.prod_eq_zero (Finset.mem_univ j);simp [Bool.eq_false_iff.mpr hj]

theorem contraction (x : Shape) (f : Predicates x) : NativeNetwork.contraction (x.tree.network (x.table f))=(x.count f:ℤ) := by
  classical
  rw [Boundary.Chain.contraction]
  have each (a : x.Port→Bool) : (∏b:Fin x.b,x.table f b (fun q=>a q.val.1)) = (if x.reducedValid f a then (1:ℤ) else 0)*2^x.unused := by
    rw [Fin.prod_univ_add]
    simp only [Shape.table,Fin.addCases_left,Fin.addCases_right,owner_product]
    exact congrArg (·*(2:ℤ)^x.unused) (predicate_product x f a)
  rw [Finset.sum_congr rfl (fun a _=>each a), ←Finset.sum_mul,Finset.sum_boole,factor]
  simp [Shape.reduced,Nat.card_eq_fintype_card,Fintype.card_subtype]
  apply congrArg Finset.card
  ext a
  simp

theorem count_bound (x : Shape) (f : Predicates x) : x.count f≤2^x.w := by
  classical
  have h := Fintype.card_le_of_injective (fun z : {b:Fin x.w→Bool // x.valid f b} => z.val) Subtype.val_injective
  simpa only [Shape.count,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using h

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.factor
#print axioms Paper7.CircuitBlocks.SparseCSP.contraction
