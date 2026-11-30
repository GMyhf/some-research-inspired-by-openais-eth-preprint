import Paper7.GlobalParityTowerPower
import Mathlib.Algebra.BigOperators.Pi

/-! For each tower level the actual basis product coefficients determine
all binary products by an explicit three-index sum. The public
coefficients arise from the original quadratic tower itself. -/
noncomputable section
namespace Paper7.GlobalParityTowerStructure
open GlobalParityTowerWords GlobalParityBinaryTower GlobalParityBinaryQuadratic
open scoped Classical BigOperators
def delta (i:Fin m):Fin m→F:=fun j=>if i=j then 1 else 0
def elem (T:Stage m) (i:Fin m):T.K:=T.coords.symm (delta i)
theorem vector (T:Stage m) (i:Fin m):T.coords (elem T i)=delta i:=T.coords.apply_symm_apply _
theorem expansion (T:Stage m) (x:T.K):x=∑i,T.coords x i • elem T i:=by
  apply T.coords.injective;rw [map_sum];ext j
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,vector,smul_eq_mul,delta,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
def triple (T:Stage m) (i j k:Fin m):F:=T.coords (elem T i*elem T j) k
theorem right_ (T:Stage m) (i k:Fin m) (y:T.K):
    T.coords (elem T i*y) k=∑j,T.coords y j*triple T i j k:=by
  calc
    _=T.coords (elem T i*(∑j,T.coords y j • elem T j)) k:=congrArg (fun z=>T.coords (elem T i*z) k) (expansion T y)
    _=_:=by simp only [Finset.mul_sum,mul_smul_comm,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,triple]
theorem product_ (T:Stage m) (x y:T.K) (k:Fin m):
    T.coords (x*y) k=∑i,T.coords x i*(∑j,T.coords y j*triple T i j k):=by
  calc
    _=T.coords ((∑i,T.coords x i • elem T i)*y) k:=congrArg (fun z=>T.coords (z*y) k) (expansion T x)
    _=_:=by simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,right_]
def last (i:ℕ):Fin (width i):=⟨width i-1,by rw [dimension];have h:=Nat.two_pow_pos i;omega⟩
theorem pivot_delta (i:ℕ):pivot i=delta (last i):=by
  induction i with
  | zero=>funext j;fin_cases j;rfl
  | succ i ih=>
    funext j;refine Fin.addCases (fun a=>?_) (fun b=>?_) j
    · change join 0 (pivot i) (Fin.castAdd _ a)=_
      rw [show join (0:Word i) (pivot i) (Fin.castAdd _ a)=0 from Fin.append_left ..]
      have no:last (i+1)≠Fin.castAdd _ a:=by
        intro h;have ix:=congrArg Fin.val h;change width i+width i-1=a.val at ix;have pos:=a.isLt;omega
      simp [delta,no]
    · change join 0 (pivot i) (Fin.natAdd _ b)=_
      rw [show join (0:Word i) (pivot i) (Fin.natAdd _ b)=pivot i b from Fin.append_right ..,ih]
      have iff_ :last (i+1)=Fin.natAdd _ b ↔ last i=b:=by
        simp only [Fin.ext_iff];change width i+width i-1=width i+b.val ↔ width i-1=b.val;have pos:=b.isLt;omega
      unfold delta;rw [if_congr iff_ rfl rfl]
theorem pivot_element (i:ℕ):elem (tower i) (last i)=(tower i).pivot:=by
  apply (tower i).coords.injective;rw [vector,←pivot_correct,pivot_delta]
#print axioms product_
#print axioms pivot_element
end Paper7.GlobalParityTowerStructure
end
