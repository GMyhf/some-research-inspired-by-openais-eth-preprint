import Paper7.GlobalTaylorDegree
import Paper7.GlobalTaylorLocalPolynomial
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Evaluate the input variables in a rational direction xT while keeping
T as an indeterminate. The nilpotent test algebra identifies every degree
component of the register operations, including all inverse convolutions. -/
noncomputable section
namespace Paper7.GlobalTaylor.Directional
open Polynomial SharedCircuit
open scoped Classical Polynomial
variable {I S:Type} [CommRing S] [Algebra ℚ S]

def delta (x:I→ℚ) (u:Terms I):ℚ[X]:=total u fun a=>C (a.2*wordValue x a.1)*X^a.1.length
def series (x:I→ℚ) (j:Jet I):ℚ[X]:=C j.origin+delta x j.tail
def ray (x:I→ℚ) (t:S) (i:I):S:=t*algebraMap ℚ S (x i)

theorem ray_word (x:I→ℚ) (t:S) (w:List I):wordValue (ray x t) w=t^w.length*algebraMap ℚ S (wordValue x w):=by
  induction w with
  | nil=>simp [wordValue]
  | cons i w ih=>
    change ray x t i*wordValue (ray x t) w=_
    rw [ih];simp only [ray,wordValue,List.map_cons,List.prod_cons,map_mul,List.length_cons,pow_succ];ring

theorem ray_nil (x:I→ℚ) (cap:ℕ) (t:S) (ht:t^(cap+1)=0):Vanishes cap (ray x t):=by
  intro w hw;rw [ray_word,pow_eq_zero_of_le (by omega:cap+1≤w.length) ht,zero_mul]

theorem ray_series (x:I→ℚ) (t:S) (j:Jet I):aeval t (series x j)=jetValue (ray x t) j:=by
  have tail (u:Terms I):aeval t (delta x u)=sumValue (ray x t) u:=by
    induction u with
    | nil=>simp [delta,total,sumValue]
    | cons a u ih=>
      change aeval t ((C (a.2*wordValue x a.1)*X^a.1.length)+delta x u)=_+sumValue _ u
      rw [map_add,ih];simp only [map_mul,aeval_C,map_pow,aeval_X,ray_word];ring
  simp only [series,map_add,aeval_C,tail,jetValue]

theorem at_origin (x:I→ℚ) (j:Jet I) (ord:Order 1 j.tail):(series x j).coeff 0=j.origin:=by
  have ht (u:Terms I) (pos:Order 1 u):(delta x u).eval 0=0:=by
    induction u with
    | nil=>simp [delta,total]
    | cons a u ih=>
      change (((C _*X^a.1.length)+delta x u):ℚ[X]).eval 0=0
      simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,zero_pow (by have:=pos a (by simp);omega : a.1.length≠0),mul_zero,zero_add];exact ih (fun b hb=>pos b (by simp [hb]))
  rw [coeff_zero_eq_eval_zero,series,eval_add,eval_C,ht _ ord,add_zero]

theorem at_one (x:I→ℚ) (j:Jet I):(series x j).eval 1=jetValue x j:=by
  have e:=ray_series x (1:ℚ) j
  have r:ray x (1:ℚ)=x:=by funext i;simp [ray]
  simpa only [aeval_def,Algebra.algebraMap_self,eval₂_id,r] using e

theorem degree (x:I→ℚ) (j:Jet I) (d:ℕ) (low:Upper d j.tail):(series x j).natDegree≤d:=by
  have h (u:Terms I) (hu:Upper d u):(delta x u).natDegree≤d:=by
    induction u with
    | nil=>simp [delta,total]
    | cons a u ih=>
      change (((C _*X^a.1.length)+delta x u):ℚ[X]).natDegree≤_
      exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_X_pow_le ..).trans (hu a (by simp))) (ih (fun b hb=>hu b (by simp [hb]))))
  exact (natDegree_add_le ..).trans (max_le (by simp) (h _ low))

def EqCut (d:ℕ) (a b:ℚ[X]):Prop:=∀k≤d,a.coeff k=b.coeff k

theorem equal_cut (d:ℕ) (a b:ℚ[X]) (same:aeval (AdjoinRoot.root (X^(d+1):ℚ[X])) a=aeval (AdjoinRoot.root (X^(d+1):ℚ[X])) b):EqCut d a b:=by
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_mk] at same
  intro k hk;have e:=X_pow_dvd_iff.mp same k (by omega);rwa [coeff_sub,sub_eq_zero] at e

def GateLaw (d:ℕ) (x:I→ℚ) {n:ℕ} (v:Fin n→Jet I) (g:Gate I n):Prop:=
  let A:=fun w=>series x (wireJet v w)
  let Y:=series x (gateJet d v g)
  match g with
  | .add a b=>EqCut d Y (A a+A b)
  | .sub a b=>EqCut d Y (A a-A b)
  | .mul a b=>EqCut d Y (A a*A b)
  | .inv a=>EqCut d (A a*Y) 1

theorem gate_law {n:ℕ} (p:Program (Gate I) n) (g:Gate I n) (orig:legal 0 (p.push g)) (d:ℕ) (x:I→ℚ):
    GateLaw d x (jet d p) g:=by
  let f:ℚ[X]:=X^(d+1)
  let t:=AdjoinRoot.root f
  have pow_:t^(d+1)=0:=by change (AdjoinRoot.mk f X)^(d+1)=0;rw [←map_pow];exact AdjoinRoot.mk_self
  have van:=ray_nil x d t pow_
  have ord (w:Wire I n):Order 1 (wireJet (jet d p) w).tail:=by
    cases w with
    | ref i=>exact (at_radius d p i).order_
    | input i=>intro a ha;obtain rfl:=List.mem_singleton.mp ha;exact le_rfl
    | constant c=>simp [wireJet,cJet,Order]
  cases g with
  | add a b=>apply equal_cut;rw [map_add,ray_series,ray_series,ray_series];simp only [gateJet,jetValue,addJet,map_add,value_add];ring
  | sub a b=>apply equal_cut;rw [map_sub,ray_series,ray_series,ray_series];simp only [gateJet,jetValue,subJet,map_sub,value_add,value_scale,map_neg,map_one];ring
  | mul a b=>apply equal_cut;rw [map_mul,ray_series,ray_series,ray_series];exact jet_mul _ van _ _
  | inv a=>
    apply equal_cut;rw [map_mul,ray_series,ray_series,map_one];apply jet_inv _ van _ _ (ord a)
    rw [wire_origin,origins];exact orig.2

end Paper7.GlobalTaylor.Directional
#print axioms Paper7.GlobalTaylor.Directional.gate_law
