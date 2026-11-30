import Paper7.NativeDfsPointMenu
import Paper7.FinitePrecisionHermiteInteger

/-! Inserting omitted grid points with order zero preserves both
integer products of the heterogeneous Hermite formula. -/
noncomputable section
namespace Paper7.NativeHermiteMachine.Mesh
open NativeDfsSchedule.Point.Menu NativeMesh NativePole NativePackets NativeCauchy FinitePrecision Finset Polynomial
open scoped BigOperators Polynomial

def coord (a q:ℕ):ℤ:=(q:ℤ)-(2^a:ℕ)
def orderAt (a u h q:ℕ):ℕ:=if q=2^a then 0 else h*(u-level (origin a) (q:Word (a+1)))
def originVal (a:ℕ):(origin a).val=2^a:=ZMod.val_natCast_of_lt (by rw [pow_succ];have p:=Nat.two_pow_pos a;omega)

theorem node_at (t:Points a u):coord a (number t).val=node (origin a) t.val:=by
  change ((t.val.val:ℕ):ℤ)-(2^a:ℕ)=((t.val.val:ℕ):ℤ)-((origin a).val:ℕ);rw [originVal]

theorem chosen_order (h:ℕ) (t:Points a u):orderAt a u h (number t).val=count h t:=by
  have neq:(number t).val≠2^a:=fun eq=>t.property.1 (ZMod.val_injective _ (eq.trans (originVal a).symm))
  rw [orderAt,if_neg neq];change h*(u-level (origin a) (slot (number t)))=_;rw [number_slot];rfl

theorem bounded_order (a u h q:ℕ):orderAt a u h q≤h*u:=by
  unfold orderAt;split <;>first | exact Nat.zero_le _ | exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem outside (q:Fin (2^(a+1))) (none:q∉listed a u):orderAt a u h q.val=0:=by
  rw [orderAt];split
  · rfl
  · rename_i off
    have neq:slot q≠origin a:=fun e=>off ((val_slot q).symm.trans ((congrArg ZMod.val e).trans (originVal a)))
    have missed:¬level (origin a) (slot q)<u:=fun yes=>none ((retained q).mpr ⟨neq,yes⟩)
    change h*(u-level (origin a) (slot q))=0;rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt missed),Nat.mul_zero]

def retainedEmbedding (a u:ℕ):Points a u ↪ Fin (2^(a+1)) where
  toFun:=number
  inj' _ _ eq:=Subtype.ext (ZMod.val_injective _ (congrArg Fin.val eq))

theorem restricted_product {R:Type*} [CommMonoid R] (t:Points a u) (F:Fin (2^(a+1))→R)
    (off:∀j,j∉listed a u→F j=1):
    ∏i∈univ.erase (number t),F i=∏j∈univ.erase t,F (number j):=by
  classical
  let e:=retainedEmbedding a u
  let set_ := (univ.erase t).map e
  have mem_ (j:Fin (2^(a+1))):j∈set_↔j∈listed a u ∧ j≠number t:=by
    constructor
    · intro hj;obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hj
      exact ⟨belongs x,fun eq=>(mem_erase.mp hx).1 (e.injective eq)⟩
    · rintro ⟨in_,neq⟩
      let x:Points a u:=⟨slot j,(retained j).mp in_⟩
      have ind:number x=j:=Fin.ext (val_slot j)
      exact Finset.mem_map.mpr ⟨x,mem_erase.mpr ⟨fun eq=>neq (ind.symm.trans (congrArg number eq)),mem_univ _⟩,ind⟩
  have subset_:set_⊆univ.erase (number t):=fun x hx=>mem_erase.mpr ⟨((mem_ x).mp hx).2,mem_univ _⟩
  have eq_:=Finset.prod_subset subset_ (fun i hi diff=>off i (fun inside=>diff ((mem_ i).mpr ⟨inside,(mem_erase.mp hi).1⟩)))
  exact eq_.symm.trans (Finset.prod_map ..)

abbrev ints (a u:ℕ) (t:Points a u):ℤ:=node (origin a) t.val
theorem products (t:Points a u) (h:ℕ):
    HermiteInteger.nodal (fun i:Fin (2^(a+1))=>coord a i.val) (fun i=>orderAt a u h i.val) (number t)=
      HermiteInteger.nodal (ints a u) (count h) t ∧
    HermiteInteger.den (fun i:Fin (2^(a+1))=>coord a i.val) (fun i=>orderAt a u h i.val) (number t)=
      HermiteInteger.den (ints a u) (count h) t:=by
  constructor
  · unfold HermiteInteger.nodal
    rw [restricted_product t _ (fun j hj=>by dsimp only;rw [outside j hj,pow_zero])]
    apply Finset.prod_congr rfl;intro q _;dsimp only;rw [chosen_order,node_at]
  · unfold HermiteInteger.den
    rw [restricted_product t _ (fun j hj=>by dsimp only;rw [outside j hj,pow_zero])]
    apply Finset.prod_congr rfl;intro q _;dsimp only;rw [chosen_order,node_at,node_at]

theorem integer_pair (t:Points a u) (h j:ℕ):
    let x:=fun i:Fin (2^(a+1))=>coord a i.val;let n:=fun i:Fin (2^(a+1))=>orderAt a u h i.val
    (HermiteInteger.numerator x n (number t) j,HermiteInteger.denominator x n (number t))=
      (HermiteInteger.numerator (ints a u) (count h) t j,HermiteInteger.denominator (ints a u) (count h) t):=by
  obtain ⟨nodal,den⟩:=products t h
  dsimp only
  simp only [HermiteInteger.numerator,HermiteInteger.denominator,HermiteInteger.integerSum,HermiteInteger.errorPoly,
    HermiteInteger.centered,nodal,den,chosen_order,node_at]
end Paper7.NativeHermiteMachine.Mesh
#print axioms Paper7.NativeHermiteMachine.Mesh.integer_pair
