import Paper7.NativeHermiteExpression
import Paper7.WordMultiTapeFamilyWindow

namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators

theorem aggregate_match (mode:Bool) (n:ℕ) (a b:ℕ→ℤ) (eq_:∀i<n,a i=b i):
    aggregate mode n a=aggregate mode n b:=by
  cases mode
  · exact Finset.sum_congr rfl (fun i hi=>eq_ i (Finset.mem_range.mp hi))
  · exact Finset.prod_congr rfl (fun i hi=>eq_ i (Finset.mem_range.mp hi))

def Recipe.pull:{k d:ℕ}→Recipe k→(Fin k→Term d)→Recipe d
  | _,_,.read x,f=>.read (Family.Window.term f x)
  | _,_,.binary o x y,f=>.binary o (x.pull f) (y.pull f)
  | _,_,.fold op n x,f=>.fold op (Family.Window.term f n) (x.pull (Family.Window.raise f))
  | _,_,.equals a b x y,f=>.equals (Family.Window.term f a) (Family.Window.term f b) (x.pull f) (y.pull f)

theorem Recipe.pulled (p:Recipe k) (f:Fin k→Term d) (v:Fin d→ℕ) (s:ℕ→ℤ) (B:ℕ):
    (p.pull f).value v s=p.value (Family.Window.args f v) s ∧
    ((p.pull f).Legal v B↔p.Legal (Family.Window.args f v) B):=by
  induction p generalizing d with
  | read x=>simp only [pull,value,Legal,Family.Window.term_value,and_self,iff_self,eq_self]
  | binary o p q ih jh=>
    obtain ⟨pv,ps⟩:=ih f v;obtain ⟨qv,qs⟩:=jh f v
    simp only [pull,value,Legal,pv,qv,ps,qs,and_self,iff_self,eq_self]
  | equals a b p q ih jh=>
    obtain ⟨pv,ps⟩:=ih f v;obtain ⟨qv,qs⟩:=jh f v
    simp only [pull,value,Legal,Family.Window.term_value,pv,qv];split <;>simp_all
  | fold mode n item ih=>
    simp only [pull,value,Legal,Family.Window.term_value]
    have each_ (j:ℕ):=(ih (Family.Window.raise f) (extend v j))
    simp only [Family.Window.raise_value] at each_
    exact ⟨aggregate_match _ _ _ _ (fun i _=>(each_ i).1),forall_congr' (fun i=>forall_congr' (fun _=>(each_ i).2))⟩

def Recipe.lift (P:Recipe k):Recipe (k+1):=P.pull (fun j=>(Term.var j).up)
theorem Recipe.lifted (P:Recipe k) (v:Fin k→ℕ) (i:ℕ) (s:ℕ→ℤ) (B:ℕ):
    P.lift.value (extend v i) s=P.value v s ∧ (P.lift.Legal (extend v i) B↔P.Legal v B):=by
  have env:Family.Window.args (fun j:Fin k=>(Term.var j).up) (extend v i)=v:=by funext z;exact Term.lifted ..
  have h:=P.pulled (fun j:Fin k=>(Term.var j).up) (extend v i) s B
  rwa [env] at h

def Recipe.pow_ (P:Recipe k) (n:Term k):Recipe k:=.fold true n P.lift
theorem Recipe.powered (P:Recipe k) (n:Term k) (v:Fin k→ℕ) (s:ℕ→ℤ) (B:ℕ):
    (P.pow_ n).value v s=(P.value v s)^n.eval v ∧ (P.Legal v B → (P.pow_ n).Legal v B):=by
  constructor
  · apply (aggregate_match true (n.eval v) _ (fun _=>P.value v s) (fun i _=>(P.lifted v i s B).1)).trans
    simp [aggregate]
  · exact fun ok i _=>(P.lifted v i s B).2.mpr ok

end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.Recipe.powered
