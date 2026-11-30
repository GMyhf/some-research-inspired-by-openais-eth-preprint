import Paper7.GlobalParityTowerCoefficientStep
import Paper7.AlgebraPermissionModulusFactor
import Paper7.AlgebraPermissionModulusTest

/-! Public tower multiplication planes, with one earlier-plane XOR for
the high-high low coefficient. Non-power candidate row numbers are
explicitly populated, so no dyadic table is supplied to the machine. -/
namespace Paper7.GlobalParityFieldPlanes
open GlobalParityTowerWords GlobalParityBinaryTower GlobalParityBinaryQuadratic GlobalParityTowerStructure
open PermissionModulusFactor PermissionModulusFold QuadraticVerifier.RankReduction.Tape
abbrev Plane:=ℕ→ℕ→ℕ→Bool
def base:Plane:=fun a b c=>decide (a=0 ∧ b=0 ∧ c=0)
def low_ (m a:ℕ):=if a<m then a else a-m
def step (m:ℕ) (u:Plane) (a b c:ℕ):Bool:=
  let x:=low_ m a;let y:=low_ m b;let z:=low_ m c
  if a<m then
    if b<m then (if c<m then u x y z else false) else (if c<m then false else u x y z)
  else if b<m then (if c<m then false else u x y z)
  else if c<m then fold Bool.xor false (fun j=>u x y j && u (m-1) j z) m else u x y z
def plane:(t:ℕ)→Plane
  | 0=>fun _ _ _=>false
  | 1=>base
  | t+2=>if (t+2)%2=0 then step ((t+2)/2) (plane ((t+2)/2)) else fun _ _ _=>false
termination_by t=>t
decreasing_by omega
theorem twice (m:ℕ) (pos:0<m):plane (2*m)=step m (plane m):=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show 2*(j+1)=(2*j)+2 by omega,plane,if_pos (by omega),show (2*j+2)/2=j+1 by omega]
def read_ (i:ℕ) (u:Plane):Prop:=∀a b c:Fin (width i),u a.val b.val c.val=bit (raw i a b c)
theorem halves_ (i:ℕ) (p:Plane) (old:read_ i p):read_ (i+1) (step (width i) p):=by
  intro a b c;let m:=width i
  have low (x:Fin (width i)):low_ m x.val=x.val:=if_pos x.isLt
  have high (x:Fin (width i)):low_ m (m+x.val)=x.val:=by rw [low_,if_neg (by omega)];omega
  have high_ (x:Fin (width i)):¬m+x.val<m:=by omega
  have dot (a b c:Fin (width i)):
      fold Bool.xor false (fun j=>p a.val b.val j && p (m-1) j c.val) m=bit (product i (pivot i) (raw i a b) c):=by
    let g:=fun j:ℕ=>if h:j<m then raw i a b ⟨j,h⟩*raw i (last i) ⟨j,h⟩ c else 0
    have eg (j:Fin m):g j.val=raw i a b j*raw i (last i) j c:=dif_pos j.isLt
    have same_:∑j:Fin m,g j.val=∑j,raw i a b j*raw i (last i) j c:=Finset.sum_congr rfl (fun j _=>eg j)
    rw [pivot_row,←same_,Fin.sum_univ_eq_sum_range g,←PermissionModulusFactor.parity]
    apply PermissionModulusTest.folds;intro j hj
    let k:Fin m:=⟨j,hj⟩
    rw [show g j=raw i a b k*raw i (last i) k c from eg k,bit_mul,←old a b k,←old (last i) k c];rfl
  have lookup (x y z:Fin (width i)):p x.val y.val z.val=bit (raw i x y z):=old x y z
  dsimp only [m] at low high high_ dot
  refine Fin.addCases (fun x=>?_) (fun x=>?_) a <;>
    refine Fin.addCases (fun y=>?_) (fun y=>?_) b <;>
    refine Fin.addCases (fun z=>?_) (fun z=>?_) c
  all_goals simp only [Fin.coe_castAdd,Fin.coe_natAdd,step,low,high,high_,if_false,if_true,
    x.isLt,y.isLt,z.isLt,ll,lh,hl,hh,join,Fin.append_left,Fin.append_right,Pi.zero_apply,lookup,dot] <;>rfl
theorem true_plane (i:ℕ):read_ i (plane (width i)):=by
  induction i with
  | zero=>intro a b c;fin_cases a;fin_cases b;fin_cases c;change plane 1 0 0 0=bit (1:F);rw [plane];rfl
  | succ i ih=>
    rw [width,←two_mul,twice _ (by rw [dimension];exact Nat.two_pow_pos _)]
    exact halves_ i _ ih
#print axioms true_plane
end Paper7.GlobalParityFieldPlanes
