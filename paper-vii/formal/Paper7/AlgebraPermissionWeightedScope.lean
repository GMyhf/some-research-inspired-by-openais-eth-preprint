import Paper7.AlgebraPermissionPositiveSupport
import Paper7.DNNFProjection

/-! Exact monomial support of a weighted local Boolean predicate.
Disjoint products splice two complete satisfying assignments. Repeated
representations and coinciding monomials are allowed. -/
namespace Paper7.PermissionWeightedScope
open Finset MvPolynomial PermissionSignedParts PermissionPositiveSupport
open scoped Classical BigOperators
noncomputable section
variable {V J:Type}[DecidableEq V](w:V→Bool→Option J)
abbrev QPoly (J:Type):=MvPolynomial J ℚ
def token (v:V)(b:Bool):J→₀ℕ:=(w v b).elim 0 (fun j=>Finsupp.single j 1)
def atom (v:V)(b:Bool):QPoly J:=(w v b).elim 1 X
def label (S:Finset V)(x:V→Bool):J→₀ℕ:=∑v∈S,token w v (x v)
def Local (S:Finset V)(F:(V→Bool)→Prop):Prop:=∀x y,(∀v∈S,x v=y v)→(F x↔F y)
def Rep (P:QPoly J)(S:Finset V)(F:(V→Bool)→Prop):Prop:=
  Nonneg P ∧ Local S F ∧ ∀m,m∈P.support ↔ ∃x,F x ∧ label w S x=m

omit [DecidableEq V] in
theorem token_poly (v:V)(b:Bool):atom w v b=monomial (token w v b) 1:=by
  cases h:w v b with
  | none=>simp only [atom,token,h,Option.elim_none];exact (C_1).symm
  | some j=>simp only [atom,token,h,Option.elim_some];rfl

omit [DecidableEq V] in
theorem label_congr (S:Finset V){x y:V→Bool}(eq:∀v∈S,x v=y v):label w S x=label w S y:=
  sum_congr rfl (fun v in_=>by rw [eq v in_])
theorem label_union {S T:Finset V}(dis:Disjoint S T)(x:V→Bool):label w (S∪T) x=label w S x+label w T x:=sum_union dis

omit [DecidableEq V] in
theorem atom_mem (v:V)(b:Bool)(m:J→₀ℕ):m∈(atom w v b).support ↔ m=token w v b:=by
  rw [token_poly,mem_support_iff,coeff_monomial];by_cases eq:token w v b=m
  · simp [eq]
  · simp [eq,Ne.symm eq]
omit [DecidableEq V] in
theorem atom_pos (v:V)(b:Bool):Nonneg (atom w v b):=by
  intro m;rw [token_poly,coeff_monomial];split <;> norm_num

omit [DecidableEq V] in
theorem literal (v:V)(b:Bool):Rep w (atom w v b) {v} (fun x=>x v=b):=by
  refine ⟨atom_pos w v b,fun x y e=>by change x v=b ↔ y v=b;rw [e v (mem_singleton_self _)],?_⟩
  intro m;rw [atom_mem];constructor
  · intro eq;exact ⟨fun _=>b,rfl,by simpa [label] using eq.symm⟩
  · rintro ⟨x,vb,eq⟩;simpa [label,vb] using eq.symm

omit [DecidableEq V] in
theorem const (b:Bool):Rep w (if b then 1 else 0) ∅ (fun _=>b=true):=by
  cases b
  · exact ⟨fun m=>by simp,fun _ _ _=>Iff.rfl,fun m=>by simp⟩
  · refine ⟨fun m=>by simp only [if_true,coeff_one];split <;> norm_num,fun _ _ _=>Iff.rfl,?_⟩
    intro m;by_cases h:m=0 <;> simp [label,h,coeff_one,eq_comm]

omit [DecidableEq V] in
theorem add {A B:QPoly J}{S:Finset V}{F G:(V→Bool)→Prop}(ra:Rep w A S F)(rb:Rep w B S G):
    Rep w (A+B) S (fun x=>F x∨G x):=by
  refine ⟨nonneg_add ra.1 rb.1,fun x y eq=>or_congr (ra.2.1 x y eq) (rb.2.1 x y eq),?_⟩
  intro m;rw [at_add ra.1 rb.1,ra.2.2,rb.2.2]
  constructor
  · rintro (⟨x,fx,eq⟩|⟨x,gx,eq⟩);exact ⟨x,Or.inl fx,eq⟩;exact ⟨x,Or.inr gx,eq⟩
  · rintro ⟨x,fx|gx,eq⟩;exact Or.inl ⟨x,fx,eq⟩;exact Or.inr ⟨x,gx,eq⟩

theorem mul {A B:QPoly J}{S T:Finset V}{F G:(V→Bool)→Prop}(ra:Rep w A S F)(rb:Rep w B T G)(dis:Disjoint S T):
    Rep w (A*B) (S∪T) (fun x=>F x∧G x):=by
  refine ⟨nonneg_mul ra.1 rb.1,fun x y eq=>and_congr (ra.2.1 x y (fun v h=>eq v (mem_union_left _ h)))
    (rb.2.1 x y (fun v h=>eq v (mem_union_right _ h))),?_⟩
  intro m;rw [at_mul ra.1 rb.1];constructor
  · rintro ⟨u,ua,v,vb,rfl⟩
    obtain ⟨x,hx,rfl⟩:=(ra.2.2 u).mp ua;obtain ⟨y,hy,rfl⟩:=(rb.2.2 v).mp vb
    let z:=DNNF.mix S x y
    have left(a)(ha:a∈S):z a=x a:=by simp [z,DNNF.mix,ha]
    have right(a)(ha:a∈T):z a=y a:=if_neg (fun h:a∈S=>disjoint_left.mp dis h ha)
    refine ⟨z,⟨(ra.2.1 z x left).mpr hx,(rb.2.1 z y right).mpr hy⟩,?_⟩
    rw [label_union w dis,label_congr w S left,label_congr w T right]
  · rintro ⟨x,⟨fx,gx⟩,rfl⟩
    exact ⟨_,(ra.2.2 _).mpr ⟨x,fx,rfl⟩,_,(rb.2.2 _).mpr ⟨x,gx,rfl⟩,(label_union w dis x).symm⟩

omit [DecidableEq V] in
theorem pred {A:QPoly J}{S:Finset V}{F G:(V→Bool)→Prop}(r:Rep w A S F)(eq:∀x,F x↔G x):Rep w A S G:=by
  have e:F=G:=funext (fun x=>propext (eq x));exact e ▸ r

#print axioms literal
#print axioms add
#print axioms mul
end
end Paper7.PermissionWeightedScope
