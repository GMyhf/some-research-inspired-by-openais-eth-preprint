import Paper7.PermissionBareRecordRelation

/-! A fixed number of bounded record indices can be searched jointly.
The search constructs all actual nested loops. Each outer parameter
and bound retains its original value through the complete tuple. -/
namespace Paper7.PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public

def Tuple:ℕ→Type
  | 0=>Unit
  | n+1=>Tuple n×ℕ
def env:{n:ℕ}→(Fin k→ℕ)→Tuple n→(Fin (k+n)→ℕ)
  | 0,v,_=>v
  | _+1,v,p=>extend (env v p.1) p.2
def bounded:{n:ℕ}→ℕ→Tuple n→Prop
  | 0,_,_=>True
  | _+1,B,p=>bounded B p.1 ∧ p.2<B
def shift (x:Term k):(n:ℕ)→Term (k+n)
  | 0=>x
  | n+1=>(shift x n).up

theorem shifted (x:Term k) (n:ℕ) (v:Fin k→ℕ) (p:Tuple n):(shift x n).eval (env v p)=x.eval v:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [shift,env,Term.lifted,ih]

def variable_ (k:ℕ):(n:ℕ)→Fin n→Term (k+n)
  | 0,i=>i.elim0
  | n+1,i=>Fin.lastCases index (fun j=>(variable_ k n j).up) i
def value:{n:ℕ}→Tuple n→Fin n→ℕ
  | 0,_,i=>i.elim0
  | _+1,p,i=>Fin.lastCases p.2 (value p.1) i
theorem variable_ok (v:Fin k→ℕ) (p:Tuple n) (i:Fin n):(variable_ k n i).eval (env v p)=value p i:=by
  induction n with
  | zero=>exact i.elim0
  | succ n ih=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rw [variable_,value,Fin.lastCases_last,Fin.lastCases_last,env,index_value]
    · rw [variable_,value,Fin.lastCases_castSucc,Fin.lastCases_castSucc,env,Term.lifted,ih]

def many (b:Term k):(n:ℕ)→Rel (k+n)→Rel k
  | 0,p=>p
  | n+1,p=>many b n (.ex (shift b n) p)

theorem many_ok (b:Term k) (n:ℕ) (p:Rel (k+n)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ):
    (many b n p).holds v m cap↔∃x:Tuple n,bounded (b.eval v) x ∧ p.holds (env v x) m cap:=by
  induction n with
  | zero=>exact ⟨fun h=>⟨(),trivial,h⟩,fun ⟨_,_,h⟩=>h⟩
  | succ n ih=>
    rw [many,ih]
    constructor
    · rintro ⟨x,ok,j,hj,yes⟩;exact ⟨(x,j),⟨ok,(shifted b n v x) ▸ hj⟩,yes⟩
    · rintro ⟨⟨x,j⟩,⟨ok,hj⟩,yes⟩;exact ⟨x,ok,j,(shifted b n v x).symm ▸ hj,yes⟩

end Paper7.PermissionBareRecordRelation
#print axioms Paper7.PermissionBareRecordRelation.many_ok
