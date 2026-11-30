import Paper7.GlobalTaylorCoefficients
import Paper7.GlobalTaylorNilpotent
import Mathlib.Algebra.MvPolynomial.Eval

/-! For cutoffs at least one, every actual output jet has total degree
at most that cutoff. Evaluation of its collected polynomial is exactly
evaluation of the register's uncollected terms. -/
noncomputable section
namespace Paper7.GlobalTaylor
open SharedCircuit MvPolynomial
open scoped Classical
variable {I:Type}

def Upper (d:ℕ) (u:Terms I):Prop:=∀a∈u,a.1.length≤d
theorem upper_trim (d:ℕ) (u:Terms I):Upper d (trim d u):=by intro a ha;exact of_decide_eq_true (List.mem_filter.mp ha).2
theorem upper_add {d:ℕ} {u v:Terms I} (hu:Upper d u) (hv:Upper d v):Upper d (u++v):=fun a ha=>(List.mem_append.mp ha).elim (hu a) (hv a)
theorem upper_scale {d:ℕ} {u:Terms I} (c:ℚ) (hu:Upper d u):Upper d (scale c u):=by
  rintro a ha;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha;exact hu b hb

theorem upper_run (d:ℕ) (hd:0<d) {n:ℕ} (p:Program (Gate I) n):∀i,Upper d (jet d p i).tail:=by
  induction p with
  | empty=>exact fun i=>Fin.elim0 i
  | push p g ih=>
    have wire (w:Wire I _):Upper d (wireJet (jet d p) w).tail:=by
      cases w with
      | ref i=>exact ih i
      | input i=>intro a ha;obtain rfl:=List.mem_singleton.mp ha;exact hd
      | constant c=>simp [Upper,wireJet,cJet]
    intro i;refine Fin.cases ?_ ih i;change Upper d (gateJet d (jet d p) g).tail
    cases g with
    | add a b=>exact upper_add (wire a) (wire b)
    | sub a b=>exact upper_add (wire a) (upper_scale _ (wire b))
    | mul a b=>exact upper_add (upper_add (upper_scale _ (wire b)) (upper_scale _ (wire a))) (upper_trim d _)
    | inv a=>exact upper_trim d _

theorem formal_bounded (d:ℕ) (u:Terms I) (hu:Upper d u) (m:I→₀ℕ) (high:d<m.degree):coeff m (formal u)=0:=by
  rw [coeff_formal];induction u with
  | nil=>rfl
  | cons a u ih=>
    have neq:exponent a.1≠m:=by intro eq_;have h:=hu a (by simp);rw [←exp_degree,eq_] at h;omega
    change select m a+total u (select m)=0;rw [select,if_neg neq,zero_add];exact ih (fun b hb=>hu b (by simp [hb]))

theorem degree_bound (d:ℕ) (hd:0<d) {n:ℕ} (p:Program (Gate I) n) (i:Fin n) :
    ∀m∈(polynomial (jet d p i)).support,m.degree≤d:=by
  intro m hm;by_contra! high
  have nz:m≠0:=by intro e;subst m;simp at high
  have e:=formal_bounded _ _ (upper_run d hd p i) m high
  apply mem_support_iff.mp hm;simp only [polynomial,coeff_add,coeff_C,if_neg nz.symm,zero_add,e]

theorem eval_word (x:I→ℚ) (w:List I) (c:ℚ):eval x (monomial (exponent w) c)=c*wordValue x w:=by
  induction w with
  | nil=>simp [exponent,wordValue]
  | cons i w ih=>
    have eq_:monomial (exponent (i::w)) c=X i*monomial (exponent w) c:=by
      rw [X,monomial_mul];simp [exponent]
    rw [eq_,map_mul,eval_X,ih];change _=c*(x i*wordValue x w);ring

theorem eval_polynomial (x:I→ℚ) (j:Jet I):eval x (polynomial j)=jetValue x j:=by
  have tail (u:Terms I):eval x (formal u)=sumValue x u:=by
    induction u with
    | nil=>simp [formal,total,sumValue]
    | cons a u ih=>
      change eval x (monomial (exponent a.1) a.2+formal u)=a.2*wordValue x a.1+sumValue x u
      rw [map_add,eval_word,ih]
  simp only [polynomial,map_add,eval_C,tail,jetValue,Algebra.algebraMap_self,RingHom.id_apply]

end Paper7.GlobalTaylor
#print axioms Paper7.GlobalTaylor.degree_bound
#print axioms Paper7.GlobalTaylor.eval_polynomial
