import Paper7.PermissionBareBoundedTuple

/-! Named fields of a fixed record tuple can be used independently of
its enclosing program depth. The finite search represents precisely
all bounded vectors of the prescribed, fixed arity. -/
namespace Paper7.PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def ofFn_:{n:ℕ}→(Fin n→ℕ)→Tuple n
  | 0,_=>()
  | n+1,f=>(ofFn_ (fun i=>f i.castSucc),f (Fin.last n))

theorem values_of (f:Fin n→ℕ):value (ofFn_ f)=f:=by
  induction n with
  | zero=>funext i;exact i.elim0
  | succ n ih=>
    funext i;refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [value,ofFn_,Fin.lastCases_last]
    · simp only [value,ofFn_,Fin.lastCases_castSucc,ih]

theorem of_values (p:Tuple n):ofFn_ (value p)=p:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    obtain ⟨q,j⟩:=p
    simp only [ofFn_,value,Fin.lastCases_last,Fin.lastCases_castSucc,ih]

theorem bound_iff (p:Tuple n) (b:ℕ):bounded b p ↔ ∀i,value p i<b:=by
  induction n with
  | zero=>exact ⟨fun _ i=>i.elim0,fun _=>trivial⟩
  | succ n ih=>
    change (bounded b p.1 ∧ p.2<b)↔_;rw [ih]
    constructor
    · rintro ⟨below,last_⟩ i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa only [value,Fin.lastCases_last] using last_
      · simpa only [value,Fin.lastCases_castSucc] using below j
    · intro all_;exact ⟨fun j=>by simpa only [value,Fin.lastCases_castSucc] using all_ j.castSucc,
        by simpa only [value,Fin.lastCases_last] using all_ (Fin.last n)⟩

theorem vector_search (b:Term k) (n:ℕ) (p:Rel (k+n)) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (P:(Fin n→ℕ)→Prop)
    (logic:∀t:Tuple n,p.holds (env v t) m cap ↔ P (value t)):
    (many b n p).holds v m cap ↔ ∃u:Fin n→ℕ,(∀i,u i<b.eval v) ∧ P u:=by
  rw [many_ok];constructor
  · rintro ⟨x,h,yes⟩;exact ⟨value x,(bound_iff x _).mp h,(logic x).mp yes⟩
  · rintro ⟨f,h,yes⟩
    refine ⟨ofFn_ f,(bound_iff ..).mpr (by rw [values_of];exact h),(logic _).mpr ?_⟩
    rwa [values_of]

end Paper7.PermissionBareRecordRelation
#print axioms Paper7.PermissionBareRecordRelation.vector_search
