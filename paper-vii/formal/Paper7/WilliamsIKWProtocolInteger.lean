import Paper7.WilliamsIKWProtocolInterface
import Mathlib.Algebra.Polynomial.Roots

/-! Integer sum-check for an arithmetized Boolean predicate. Substituting
a free integer in one slot gives a genuine univariate polynomial
of bounded degree even after the previous answers are fixed. -/
namespace Paper7.WilliamsIKW.SumCheck
abbrev ZPoly:=_root_.Polynomial ℤ
inductive Expr where
  | literal (z:ℤ)
  | slot (i:ℕ)
  | add (x y:Expr)
  | sub (x y:Expr)
  | mul (x y:Expr)
def Expr.at_ {R:Type} [CommRing R] (v:List R):Expr→R
  | .literal z=>(z:R)
  | .slot i=>v[i]?.getD 0
  | .add x y=>x.at_ v+y.at_ v
  | .sub x y=>x.at_ v-y.at_ v
  | .mul x y=>x.at_ v*y.at_ v
def Expr.degree:Expr→ℕ
  | .literal _=>0
  | .slot _=>1
  | .add x y|.sub x y=>max x.degree y.degree
  | .mul x y=>x.degree+y.degree
theorem natural {R T:Type} [CommRing R] [CommRing T] (f:R→+*T) (x:Expr) (v:List R):
    f (x.at_ v)=x.at_ (v.map f) := by
  induction x with
  | literal z=>exact map_intCast f z
  | slot i=>simp only [Expr.at_,List.getElem?_map];cases v[i]? <;>simp
  | add a b ha hb=>simp only [Expr.at_,map_add,ha,hb]
  | sub a b ha hb=>simp only [Expr.at_,map_sub,ha,hb]
  | mul a b ha hb=>simp only [Expr.at_,map_mul,ha,hb]
theorem degree_bound (x:Expr) (v:List ZPoly) (small:∀p∈v,p.natDegree≤1):(x.at_ v).natDegree≤x.degree:=by
  induction x with
  | literal z=>change (z:ZPoly).natDegree≤0;rw [←_root_.Polynomial.C_eq_intCast (R:=ℤ) z,_root_.Polynomial.natDegree_C]
  | slot i=>
    simp only [Expr.at_,Expr.degree]
    cases h:v[i]? with
    | none=>simp
    | some p=>exact small p (List.mem_of_getElem? h)
  | add a b ha hb=>exact (_root_.Polynomial.natDegree_add_le ..).trans (max_le_max ha hb)
  | sub a b ha hb=>exact (_root_.Polynomial.natDegree_sub_le ..).trans (max_le_max ha hb)
  | mul a b ha hb=>exact (_root_.Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add ha hb)
def bit (b:Bool):ℤ:=if b then 1 else 0
def atBits (x:Expr) (pre:List ℤ) (post:List Bool):=x.at_ (pre++post.map bit)
noncomputable def line (e:Expr) (pre:List ℤ) (post:List Bool):ZPoly:=
  e.at_ (pre.map _root_.Polynomial.C++_root_.Polynomial.X::(post.map (fun b=>_root_.Polynomial.C (bit b))))
theorem line_eval (e:Expr) (pre:List ℤ) (post:List Bool) (z:ℤ):
    (line e pre post).eval z=atBits e (pre++[z]) post := by
  unfold line;rw [←_root_.Polynomial.coe_evalRingHom,natural]
  simp [atBits,List.map_map,Function.comp_def,List.append_assoc]
theorem line_degree (e:Expr) (pre:List ℤ) (post:List Bool):(line e pre post).natDegree≤e.degree:=by
  apply degree_bound;intro p inside
  rcases List.mem_append.mp inside with before|rest
  · obtain ⟨_,_,rfl⟩:=List.mem_map.mp before;simp
  · rcases List.mem_cons.mp rest with rfl|after
    · simp
    · obtain ⟨_,_,rfl⟩:=List.mem_map.mp after;simp
def cube {R:Type} [Add R]:ℕ→(List Bool→R)→R
  | 0,f=>f []
  | k+1,f=>cube k (fun bs=>f (false::bs))+cube k (fun bs=>f (true::bs))
theorem cube_map {R T:Type} [AddMonoid R] [AddMonoid T] (f:R→+T) (k:ℕ) (g:List Bool→R):
    f (cube k g)=cube k (fun v=>f (g v)):=by
  induction k generalizing g with | zero=>rfl | succ k ih=>rw [cube,map_add,ih,ih];rfl
theorem cube_degree (k D:ℕ) (f:List Bool→ZPoly) (bound:∀v,(f v).natDegree≤D):(cube k f).natDegree≤D:=by
  induction k generalizing f with
  | zero=>exact bound []
  | succ k ih=>exact (_root_.Polynomial.natDegree_add_le ..).trans (max_le (ih _ (fun v=>bound (false::v))) (ih _ (fun v=>bound (true::v))))
def total (e:Expr) (pre:List ℤ) (k:ℕ):=cube k (atBits e pre)
noncomputable def honest (e:Expr) (k:ℕ) (pre:List ℤ):ZPoly:=cube k (line e pre)
theorem honest_eval (e:Expr) (k:ℕ) (pre:List ℤ) (z:ℤ):(honest e k pre).eval z=total e (pre++[z]) k := by
  unfold honest total;change ((_root_.Polynomial.evalRingHom z).toAddMonoidHom) (cube k (line e pre))=_
  rw [cube_map]
  exact congrArg (cube k) (funext (fun v=>line_eval e pre v z))
theorem honest_degree (e:Expr) (k:ℕ) (pre:List ℤ):(honest e k pre).natDegree≤e.degree:=cube_degree _ _ _ (line_degree e pre)
theorem cut (e:Expr) (pre:List ℤ) (k:ℕ):total e pre (k+1)=(honest e k pre).eval 0+(honest e k pre).eval 1:=by
  rw [honest_eval,honest_eval];unfold total;rw [cube]
  apply congrArg₂ (·+·) <;>apply congrArg (cube k) <;>funext v <;>simp [atBits,bit,List.append_assoc]
end Paper7.WilliamsIKW.SumCheck
#print axioms Paper7.WilliamsIKW.SumCheck.cut
#print axioms Paper7.WilliamsIKW.SumCheck.honest_degree
