import Paper7.MainUniformIncidenceTerms

/-! Semantics of a signed incidence file, including empty factors,
repeated occurrences, and absent primary marker fields. -/
noncomputable section
namespace Paper7.MainUniform.MarkedIncidence.Source
open Postfix JetCompilation JetTerms GroupTerms Scope ScanLayout MainGroups MainDifferences Polynomial
open scoped BigOperators Polynomial
variable {S:Type} [CommRing S] [Algebra ℚ S]

def hit (p:MarkedIncidence.Source) (A:Finset (Fin p.c.V)) (i:Fin p.c.I):Prop:=
  decide (p.c.var i∈A)=p.sign i
instance (p:MarkedIncidence.Source) (A:Finset (Fin p.c.V)) (i:Fin p.c.I):Decidable (p.hit A i):=inferInstanceAs (Decidable (_=_))
def holds (p:MarkedIncidence.Source) (A:Finset (Fin p.c.V)):Prop:=∀f:Fin p.c.F,∃i:Occ p.c f,p.hit A i.val
instance (p:MarkedIncidence.Source) (A:Finset (Fin p.c.V)):Decidable (p.holds A):=Fintype.decidableForallFintype
def primary (p:MarkedIncidence.Source) (x:ℕ→S) (v:Fin p.c.V) (b:Bool):S:=(p.pin v b).elim 1 (fun i=>x i.val)
def count (p:MarkedIncidence.Source) (x:ℕ→S):S:=∑A:Finset (Fin p.c.V),if p.holds A then mark (p.primary x) A else 0

theorem mark_value (p:MarkedIncidence.Source) (x:ℕ→S) (v:Fin p.c.V) (b:Bool):p.d.weight x v b=p.primary x v b:=by
  change atomValue p.W x (marker p.W (p.pin v b))=Option.elim _ _ _
  cases h:p.pin v b with
  | none=>change atomValue p.W x (SignedLiteral.arg p.W 1 1)=1
          rw [SignedLiteral.value _ _ _ _ (SignedLiteral.small _ p.wide (by decide)) (SignedLiteral.small _ p.wide (by decide))]
          simp
  | some i=>rfl

omit [Algebra ℚ S] in
theorem factor_value (p:MarkedIncidence.Source) (A:Finset (Fin p.c.V)) (f:Fin p.c.F):
    MvPolynomial.eval (fun i:Occ p.c f=>point A (p.c.var i.val)) (p.d.formula f)=
      if ∃i:Occ p.c f,p.hit A i.val then (1:S) else 0:=by
  classical
  rw [Data.formula,map_sub,map_one,map_prod]
  have one (j:Occ p.c f):
      MvPolynomial.eval (fun i:Occ p.c f=>point A (p.c.var i.val))
        (if p.d.sign j.val then 1-MvPolynomial.X j else MvPolynomial.X j)=if ¬p.hit A j.val then (1:S) else 0:=by
    change MvPolynomial.eval _ (if p.sign j.val then _ else _)=_
    by_cases sg:p.sign j.val <;>by_cases bit:p.c.var j.val∈A <;>simp [point,hit,bit,sg]
  simp_rw [one]
  rw [Fintype.prod_boole]
  by_cases h:∃i:Occ p.c f,p.hit A i.val
  · rw [if_pos h,if_neg (by simpa using h)];simp
  · rw [if_neg h,if_pos (by simpa using h)];simp

theorem boolean_sum (p:MarkedIncidence.Source) (x:ℕ→S):
    (∑A,mark (p.d.weight x) A*MvPolynomial.eval (fun i:Σf,Occ p.c f=>point A (p.c.var i.2.val)) (whole p.d.formula))=p.count x:=by
  classical
  apply Finset.sum_congr rfl;intro A _
  have convert_ (f:Fin p.c.F):
      MvPolynomial.eval (fun i:Σf,Occ p.c f=>point A (p.c.var i.2.val)) (MvPolynomial.rename (Sigma.mk f) (p.d.formula f))=
        if ∃i:Occ p.c f,p.hit A i.val then (1:S) else 0:=by rw [MvPolynomial.eval_rename];exact p.factor_value A f
  rw [whole,map_prod];simp_rw [convert_]
  rw [Fintype.prod_boole]
  have markers:p.d.weight x=p.primary x:=funext (fun v=>funext (p.mark_value x v))
  rw [markers]
  change _*(if p.holds A then _ else _)=if p.holds A then _ else _
  by_cases ok:p.holds A <;>simp [ok]

omit [Algebra ℚ S] in
theorem degree (p:MarkedIncidence.Source):((whole p.d.formula):MvPolynomial (Σf,Occ p.c f) S).totalDegree≤p.c.I:=by
  classical
  have local_ (f:Fin p.c.F):(p.d.formula (S:=S) f).totalDegree≤Fintype.card (Occ p.c f):=by
    cases subsingleton_or_nontrivial S with
    | inl _=>rw [Subsingleton.elim (p.d.formula (S:=S) f) 0];simp
    | inr _=>
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le (by simp)
      apply (MvPolynomial.totalDegree_finset_prod _ _).trans
      calc _≤∑_j:Occ p.c f,1:=Finset.sum_le_sum (fun j _=>by
             split
             · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
             · simp)
           _=_:=by simp
  apply (MvPolynomial.totalDegree_finset_prod _ _).trans
  calc _≤∑f:Fin p.c.F,Fintype.card (Occ p.c f):=Finset.sum_le_sum (fun f _=>(MvPolynomial.totalDegree_rename_le _ _).trans (local_ f))
       _=p.c.I:=by simpa only [Occ,Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr (Equiv.sigmaFiberEquiv p.c.fac)

theorem coefficient (p:MarkedIncidence.Source) (x:ℕ→S) (capacity:p.c.I*p.k<p.c.Q*p.J):
    (meaning p.W x p.term_).coeff p.q=p.count x:=by
  have points:(MainSparse.point p.c.Q)=MainLayout.node:=by funext i;simp [MainSparse.point,MainLayout.node]
  have distinct:Function.Injective (MainLayout.node (Q:=p.c.Q)):=points ▸ MainSparse.point_inj _
  have h:=ScanLayout.reconstruct p.c p.lo p.k p.q MainLayout.node distinct (fun i=>by simp [MainLayout.node];positivity)
    p.d.formula (p.d.weight x) ((Nat.mul_le_mul_right p.k (p.degree (S:=S))).trans_lt capacity)
  rw [←p.boolean_sum x,h]
  let pos:Fin p.J:=⟨p.q,Nat.lt_succ_self _⟩
  have z:=scalar_eval (J:=p.J) p.W 0 x p.wide (by decide) pos
  change (meaning p.W x (scalar _ p.W 0)).coeff p.q=_ at z
  rw [term_,fold_add,List.map_ofFn,List.sum_ofFn,coeff_add,finset_sum_coeff,z]
  simp only [Int.cast_zero,map_zero,coeff_zero,zero_add,Function.comp_apply]
  apply Finset.sum_congr rfl;intro t _
  apply ((p.reverse t).dot x (p.node t).term_).trans
  apply Finset.sum_congr rfl;intro j _
  have w:Hermite.Layer.coefficient ((p.reverse t).query j)=MainHermite.weight MainLayout.node distinct p.J t j:=by
    change MainHermite.weight (MainSparse.point p.c.Q) _ p.J t j=_
    simp only [points]
  rw [w]
  exact congrArg (fun r=>algebraMap ℚ S _*r) ((p.node t).coefficients x j)
end Paper7.MainUniform.MarkedIncidence.Source
#print axioms Paper7.MainUniform.MarkedIncidence.Source.boolean_sum
#print axioms Paper7.MainUniform.MarkedIncidence.Source.coefficient
