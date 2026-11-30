import Paper7.MainUniformJetValues

/-! All truncation is coefficientwise through the requested order. This
congruence allows replacing every leaf polynomial before shared lowering. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation
open Postfix Dag Polynomial
open scoped BigOperators Polynomial
variable {S:Type} [CommRing S]
def Same (J:ℕ) (a b:S[X]):Prop:=∀k:Fin J,a.coeff k.val=b.coeff k.val
namespace Same
theorem refl (J:ℕ) (a:S[X]):Same J a a:=fun _=>rfl
theorem trans {J:ℕ} {a b c:S[X]} (h:Same J a b) (g:Same J b c):Same J a c:=fun j=>(h j).trans (g j)
theorem add {J:ℕ} {a b c d:S[X]} (h:Same J a b) (g:Same J c d):Same J (a+c) (b+d):=by
  intro j;simp only [coeff_add,h j,g j]
theorem mul {J:ℕ} {a b c d:S[X]} (h:Same J a b) (g:Same J c d):Same J (a*c) (b*d):=by
  intro j;simp only [coeff_mul];apply Finset.sum_congr rfl;intro p hp
  have ht:=Finset.mem_antidiagonal.mp hp
  have hl:p.1<J:=by have:=j.isLt;omega
  have hr:p.2<J:=by have:=j.isLt;omega
  rw [h ⟨_,hl⟩,g ⟨_,hr⟩]
theorem sum {I:Type} (F:Finset I) {a b:I→S[X]} (h:∀i∈F,Same J (a i) (b i)):Same J (∑i∈F,a i) (∑i∈F,b i):=by
  classical
  induction F using Finset.induction with
  | empty=>simp only [Finset.sum_empty];exact refl J (0:S[X]) 
  | insert i F fresh ih=>rw [Finset.sum_insert fresh,Finset.sum_insert fresh];exact add (h i (Finset.mem_insert_self ..)) (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk)))
theorem product {I:Type} (F:Finset I) {a b:I→S[X]} (h:∀i∈F,Same J (a i) (b i)):Same J (∏i∈F,a i) (∏i∈F,b i):=by
  classical
  induction F using Finset.induction with
  | empty=>simp only [Finset.prod_empty];exact refl J (1:S[X]) 
  | insert i F fresh ih=>rw [Finset.prod_insert fresh,Finset.prod_insert fresh];exact mul (h i (Finset.mem_insert_self ..)) (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk)))
end Same

theorem fold_add [Algebra ℚ S] (W:ℕ) (x:ℕ→S) (a:Term J) (xs:List (Term J)):
    meaning W x (Term.folded false a xs)=meaning W x a+(xs.map (meaning W x)).sum:=by
  induction xs generalizing a with
  | nil=>simp [Term.folded]
  | cons z us ih=>change meaning W x (Term.folded false (.binary false a z) us)=_
                  rw [ih];simp only [meaning,List.map_cons,List.sum_cons,add_assoc]
theorem fold_mul [Algebra ℚ S] (W:ℕ) (x:ℕ→S) (a:Term J) (xs:List (Term J)):
    meaning W x (Term.folded true a xs)=meaning W x a*(xs.map (meaning W x)).prod:=by
  induction xs generalizing a with
  | nil=>simp [Term.folded]
  | cons z us ih=>change meaning W x (Term.folded true (.binary true a z) us)=_
                  rw [ih];simp only [meaning,List.map_cons,List.prod_cons,mul_assoc]

theorem folded_sum [Algebra ℚ S] (W:ℕ) (x:ℕ→S) (a:Term J) (ts:Fin n→Term J) (p:Fin n→S[X])
    (zero:Same J (meaning W x a) 0) (entry:∀i,Same J (meaning W x (ts i)) (p i)):
    Same J (meaning W x (Term.folded false a (List.ofFn ts))) (∑i,p i):=by
  rw [fold_add,List.map_ofFn,List.sum_ofFn]
  simpa only [zero_add] using zero.add (Same.sum Finset.univ (fun i _=>entry i))
theorem folded_product [Algebra ℚ S] (W:ℕ) (x:ℕ→S) (a:Term J) (ts:Fin n→Term J) (p:Fin n→S[X])
    (one:Same J (meaning W x a) 1) (entry:∀i,Same J (meaning W x (ts i)) (p i)):
    Same J (meaning W x (Term.folded true a (List.ofFn ts))) (∏i,p i):=by
  rw [fold_mul,List.map_ofFn,List.prod_ofFn]
  simpa only [one_mul] using one.mul (Same.product Finset.univ (fun i _=>entry i))
end Paper7.MainUniform.JetCompilation
#print axioms Paper7.MainUniform.JetCompilation.folded_product
#print axioms Paper7.MainUniform.JetCompilation.folded_sum
