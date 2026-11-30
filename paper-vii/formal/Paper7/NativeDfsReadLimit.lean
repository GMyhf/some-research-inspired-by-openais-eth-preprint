import Paper7.NativeDfsMicrocode

namespace Paper7.NativeDfsBudget.Micro
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree PermissionBareRecordRelation

def limit:{k:ℕ}→Term k→Rel k→Rel k
  | _,_,.pure_ t=>.pure_ t
  | _,n,.read a=>.and (less a n) (.read a)
  | _,n,.not p=>.not (limit n p)
  | _,n,.and p e=>.and (limit n p) (limit n e)
  | _,n,.or p e=>.or (limit n p) (limit n e)
  | _,n,.ex t p=>.ex t (limit n.up p)

theorem limited (p:Rel k) (n:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (N:ℕ) (room:n.eval v≤N):
    (limit n p).holds v m N ↔ p.holds v m (n.eval v):=by
  induction p with
  | pure_ t=>rfl
  | read a=>
    simp only [limit,Rel.holds,less_value]
    constructor
    · exact fun ⟨i,_,h⟩=>⟨i,h⟩
    · exact fun ⟨i,h⟩=>⟨i,i.trans_le room,h⟩
  | not p ih=>exact not_congr (ih n v room)
  | and p u hp hu=>exact and_congr (hp n v room) (hu n v room)
  | or p u hp hu=>exact or_congr (hp n v room) (hu n v room)
  | ex u p ih=>
    simp only [limit,Rel.holds]
    apply exists_congr;intro j;apply and_congr_right;intro _
    simpa only [Term.lifted] using ih n.up (extend v j) (by simpa only [Term.lifted] using room)

end Paper7.NativeDfsBudget.Micro
#print axioms Paper7.NativeDfsBudget.Micro.limited
