import Paper7.PermissionBarePublicFormula
import Paper7.WordMultiTapeFamilyWindow

/-! A bounded record relation may combine many measured fields, public
arithmetic and physical RAM bits. Every read checks the real prefix
limit, including reads made along false candidates of the search. -/
namespace Paper7.PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public
open PermissionExposedPackingFormula PermissionBarePublicFormula
inductive Rel : ℕ→Type where
  | pure_ (t:Test k):Rel k
  | read (i:Term k):Rel k
  | not (p:Rel k):Rel k
  | and (p q:Rel k):Rel k
  | or (p q:Rel k):Rel k
  | ex (n:Term k) (p:Rel (k+1)):Rel k

def Rel.holds:{k:ℕ}→Rel k→(Fin k→ℕ)→(ℤ→Bool)→ℕ→Prop
  | _,.pure_ t,v,_,_=>t.holds v
  | _,.read i,v,m,n=>i.eval v<n ∧ m (i.eval v)=true
  | _,.not p,v,m,n=>¬p.holds v m n
  | _,.and p q,v,m,n=>p.holds v m n ∧ q.holds v m n
  | _,.or p q,v,m,n=>p.holds v m n ∨ q.holds v m n
  | _,.ex t p,v,m,n=>∃j<t.eval v,p.holds (extend v j) m n

def Rel.compile:{k:ℕ}→Rel k→Term k→Formula k
  | _,.pure_ t,_=>formula t
  | _,.read i,n=>.branch ((i.plus (.constant 1)).minus n) (.constant 0) (.bit i) (.fixed false)
  | _,.not p,n=>.same false (p.compile n)
  | _,.and p q,n=>.binary (· && ·) (p.compile n) (q.compile n)
  | _,.or p q,n=>.binary (· || ·) (p.compile n) (q.compile n)
  | _,.ex t p,n=>.any t (p.compile n.up)

theorem Rel.compiled (p:Rel k) (n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    Means (p.compile n) v m (n.eval v) (p.holds v m (n.eval v)):=by
  induction p with
  | pure_ t=>exact meaning t v m _
  | read i=>
    let a:=i.eval v;let N:=n.eval v
    by_cases lo:a<N
    · apply PermissionExposedPackingFormula.if_true ((i.plus (.constant 1)).minus n) (.constant 0) _ _ (show a+1-N=0 by omega)
      exact equal (read_ i v m N lo Iff.rfl) ⟨fun h=>⟨lo,h⟩,And.right⟩
    · apply PermissionExposedPackingFormula.if_false ((i.plus (.constant 1)).minus n) (.constant 0) _ _ (show a+1-N≠0 by omega)
      exact equal (no v m N) ⟨False.elim,fun h=>lo h.1⟩
  | not p ih=>exact negative _ (ih n v)
  | and p q hp hq=>exact both _ _ (hp n v) (hq n v)
  | or p q hp hq=>exact either _ _ (hp n v) (hq n v)
  | ex t p ih=>
    exact any_ t _ v m _ _ (fun j _=>by simpa only [Term.lifted] using ih n.up (extend v j))

def Test.pull:{k d:ℕ}→Test k→(Fin k→Term d)→Test d
  | _,_,.eq x y,u=>.eq (Family.Window.term u x) (Family.Window.term u y)
  | _,_,.neg p,u=>.neg (Test.pull p u)
  | _,_,.both p q,u=>.both (Test.pull p u) (Test.pull q u)
  | _,_,.some_ n p,u=>.some_ (Family.Window.term u n) (Test.pull p (Family.Window.raise u))

theorem pull_test (p:Test k) (u:Fin k→Term d) (v:Fin d→ℕ):
    (Test.pull p u).holds v ↔ p.holds (Family.Window.args u v):=by
  induction p generalizing d with
  | eq x y=>simp only [Test.pull,Test.holds,Family.Window.term_value]
  | neg p h=>exact not_congr (h u v)
  | both p q hp hq=>exact and_congr (hp u v) (hq u v)
  | some_ n p ih=>simp only [Test.pull,Test.holds,Family.Window.term_value,ih,Family.Window.raise_value]

def Rel.pull:{k d:ℕ}→Rel k→(Fin k→Term d)→Rel d
  | _,_,.pure_ t,u=>.pure_ (Test.pull t u)
  | _,_,.read i,u=>.read (Family.Window.term u i)
  | _,_,.not p,u=>.not (p.pull u)
  | _,_,.and p q,u=>.and (p.pull u) (q.pull u)
  | _,_,.or p q,u=>.or (p.pull u) (q.pull u)
  | _,_,.ex n p,u=>.ex (Family.Window.term u n) (p.pull (Family.Window.raise u))

theorem Rel.pulled (p:Rel k) (u:Fin k→Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (n:ℕ):
    (p.pull u).holds v m n ↔ p.holds (Family.Window.args u v) m n:=by
  induction p generalizing d with
  | pure_ t=>exact pull_test t u v
  | read i=>simp only [Rel.pull,Rel.holds,Family.Window.term_value]
  | not p h=>exact not_congr (h u v)
  | and p q hp hq=>exact and_congr (hp u v) (hq u v)
  | or p q hp hq=>exact or_congr (hp u v) (hq u v)
  | ex n p ih=>simp only [Rel.pull,Rel.holds,Family.Window.term_value,ih,Family.Window.raise_value]

end Paper7.PermissionBareRecordRelation
#print axioms Paper7.PermissionBareRecordRelation.Rel.compiled
