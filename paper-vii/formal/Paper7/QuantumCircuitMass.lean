import Paper7.QuantumGateIsometries
import Mathlib.Algebra.Star.BigOperators

/-! Local column orthogonality preserves mass on the original full
basis. The single- and two-wire slices have arbitrary residual wires. -/
noncomputable section
namespace Paper7.QuantumMass
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit QuantumIsometry
open scoped BigOperators
def energy {I:Type} [Fintype I] (v:I→ℂ):ℂ:=∑i,star (v i)*v i
def localAction {I:Type} [Fintype I] (A:I→I→ℂ) (v:I→ℂ) (i:I):ℂ:=∑a,A i a*v a
theorem isometry {I:Type} [Fintype I] [DecidableEq I] (A:I→I→ℂ)
    (unitary:∀a b,(∑y,star (A y a)*A y b)=if a=b then 1 else 0) (v:I→ℂ):
    energy (localAction A v)=energy v:=by
  let f:=fun y a b=>((star (v a)*v b)*(star (A y a)*A y b))
  have row (y:I):star (localAction A v y)*localAction A v y=∑a,∑b,f y a b:=by
    unfold localAction;rw [star_sum,Fintype.sum_mul_sum];apply Finset.sum_congr rfl
    intro a _;apply Finset.sum_congr rfl;intro b _;simp [f,star_mul];ring
  have col (a b:I):(∑y,f y a b)=(star (v a)*v b)*(if a=b then 1 else 0):=by
    unfold f;rw [←Finset.mul_sum,unitary]
  unfold energy;simp_rw [row]
  rw [Finset.sum_comm];simp_rw [Finset.sum_comm (t:=Finset.univ) (f:=fun y b=>f y _ b),col,mul_ite,mul_zero,mul_one]
  simp
abbrev Off₁ (i:Fin n):={z:Fin n // z≠i}→Bool
abbrev Off₂ (i j:Fin n):={z:Fin n // z≠i ∧ z≠j}→Bool
def slice₁ (i:Fin n):Basis n≃Off₁ i×Bool where
  toFun y:=(fun z=>y z.val,y i)
  invFun s:=fun z=>if h:z=i then s.2 else s.1 ⟨z,h⟩
  left_inv y:=by funext z;by_cases h:z=i <;>simp [h]
  right_inv s:=by
    apply Prod.ext
    · funext z;simp [z.property]
    · simp
def slice₂ (i j:Fin n) (ne:i≠j):Basis n≃Off₂ i j×Pair where
  toFun y:=(fun z=>y z.val,side y i j)
  invFun s:=fun z=>if h:z=i then s.2.1 else if q:z=j then s.2.2 else s.1 ⟨z,h,q⟩
  left_inv y:=by funext z;by_cases h:z=i <;>by_cases h':z=j <;>simp [side,h,h',ne.symm]
  right_inv s:=by
    apply Prod.ext
    · funext z;simp [z.property.1,z.property.2]
    · simp [side,ne.symm]
theorem on_slice {I O X:Type} [Fintype I] [Fintype O] [Fintype X] [DecidableEq I]
    (e:X≃O×I) (A:I→I→ℂ) (unitary:∀a b,(∑y,star (A y a)*A y b)=if a=b then 1 else 0)
    (v w:X→ℂ) (h:∀o i,w (e.symm (o,i))=localAction A (fun a=>v (e.symm (o,a))) i):
    energy w=energy v:=by
  unfold energy
  rw [←Equiv.sum_comp e.symm (fun y=>star (w y)*w y),←Equiv.sum_comp e.symm (fun y=>star (v y)*v y),
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro o _;simp_rw [h];exact isometry A unitary _
theorem patched₁ (i:Fin n) (o:Off₁ i) (a b:Bool):Function.update ((slice₁ i).symm (o,b)) i a=(slice₁ i).symm (o,a):=by
  funext z;by_cases h:z=i <;>simp [slice₁,Function.update_apply,h]
theorem patched₂ (i j:Fin n) (ne:i≠j) (o:Off₂ i j) (a b:Pair):patch ((slice₂ i j ne).symm (o,b)) i j a=(slice₂ i j ne).symm (o,a):=by
  funext z;by_cases h:z=i
  · subst z;simp [patch,set2,slice₂,ne]
  · by_cases r:z=j <;>simp [patch,set2,slice₂,Function.update_apply,h,r,ne.symm]
theorem one (i:Fin n) (g:Single) (v:State n):energy (oneStep i (oneGate g) v)=energy v:=by
  apply on_slice (slice₁ i) _ (original1 g) v
  intro o b;rw [localAction,Fintype.sum_bool,oneStep,patched₁,patched₁];simp [slice₁,add_comm]
theorem two (i j:Fin n) (ne:i≠j) (g:Double) (v:State n):energy (twoStep i j (twoGate g) v)=energy v:=by
  apply on_slice (slice₂ i j ne) _ (original2 g) v
  intro o b;unfold localAction twoStep;simp_rw [patched₂];simp [slice₂,side,ne.symm]
theorem whole (gs:List (Gate n)) (v:State n):energy (applyAll exactGate gs v)=energy v:=by
  induction gs generalizing v with
  | nil=>rfl
  | cons g gs ih=>
    rw [applyAll,LinearMap.comp_apply,ih]
    cases g with | single i g=>exact one i g v | double i j ne g=>exact two i j ne g v
theorem normalized (gs:List (Gate n)) (x:Basis n):(∑y:Basis n,QuantumMarginal.prob gs x y)=1:=by
  classical
  have h:=whole gs (input x)
  have mass (w:ℂ):star w*w=((Complex.normSq w):ℂ):=(mul_comm ..).trans (Complex.mul_conj _)
  rw [energy,energy] at h;simp_rw [mass] at h
  have sum_rhs:(∑y:Basis n,((Complex.normSq (input x y)):ℂ))=1:=by
    have each (y:Basis n):((Complex.normSq (input x y)):ℂ)=if y=x then 1 else 0:=by by_cases h:y=x <;>simp [input,h]
    simp [each]
  rw [sum_rhs] at h
  have eq:((∑y:Basis n,QuantumMarginal.prob gs x y:ℝ):ℂ)=1:=(map_sum Complex.ofRealHom _ _).trans h
  exact_mod_cast eq
#print axioms normalized
end Paper7.QuantumMass
end
