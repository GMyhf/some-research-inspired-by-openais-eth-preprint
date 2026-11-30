import Paper7.NativeDfsRelMachine
import Paper7.NativeDfsBankAction

/-! A fixed bounded formula generates the physical bit updates.
Its only public numerical parameters are the list length and the
one-hot radix. The top fields and every weight come from actual RAM. -/
namespace Paper7.NativeDfsBudget.Micro
open Bank WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open PermissionBareRecordRelation Public

def one (t:Term k):Term k:=t.plus (.constant 1)
def less (x y:Term k):Rel k:=.pure_ (.eq ((one x).minus y) (.constant 0))
def leq (x y:Term k):Rel k:=.pure_ (.eq (x.minus y) (.constant 0))
def eqv (x y:Term k):Rel k:=.pure_ (.eq x y)
def either (b l r:Rel k):Rel k:=.or (.and b l) (.and (.not b) r)
open Classical in
theorem either_holds (b l r:Rel k) (v:Fin k→ℕ) (m:ℤ→Bool) (N:ℕ):
    (either b l r).holds v m N ↔ if b.holds v m N then l.holds v m N else r.holds v m N:=by
  classical
  by_cases h:b.holds v m N <;>simp [either,Rel.holds,h]
theorem leq_value (x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (N:ℕ):
    (leq x y).holds v m N ↔ x.eval v≤y.eval v:=by
  change (x.eval v-y.eval v=0 ↔ _)
  omega
theorem less_value (x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (N:ℕ):
    (less x y).holds v m N ↔ x.eval v<y.eval v:=by
  change (x.eval v+1-y.eval v=0 ↔ _)
  omega
theorem eqv_value (x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (N:ℕ):
    (eqv x y).holds v m N ↔ x.eval v=y.eval v:=Iff.rfl

def W (q i val:Term k):Term k:=(q.plus (i.times q)).plus val
def B (q:Term k):Term k:=q.plus (q.times q)
def R (q i:Term k):Term k:=(B q).plus (((Term.constant 3).times i).times q)
def F (q i:Term k) (f:ℕ) (val:Term k):Term k:=((R q i).plus ((Term.constant f).times q)).plus val
def cells (q i p m c a:Term k):Rel k:=
  .or (eqv a (F q i 0 p)) (.or (eqv a (F q i 1 m)) (eqv a (F q i 2 c)))
def pickWeight (q D d w:Term k):Rel k:=
  either (less d D) (.read (W q d w)) (eqv w (.constant 0))

theorem W_value (q i j:Term k) (v:Fin k→ℕ):(W q i j).eval v=weightsAt (q.eval v) (i.eval v) (j.eval v):=by simp only [W,weightsAt,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem R_value (q i:Term k) (v:Fin k→ℕ):(R q i).eval v=start (q.eval v) (i.eval v):=by simp only [R,B,start,base,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem F_value (q i:Term k) (f:ℕ) (j:Term k) (v:Fin k→ℕ):(F q i f j).eval v=field (q.eval v) (i.eval v) f (j.eval v):=by simp only [F,Bank.field,R_value,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem cells_value (q i p m c a:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (N:ℕ):
    (cells q i p m c a).holds v ram N ↔ liveCell (q.eval v) (i.eval v) ⟨p.eval v,m.eval v,c.eval v⟩ (a.eval v):=by simp only [cells,Rel.holds,eqv_value,F_value,liveCell]

def readAt (N:ℕ) (ram:ℤ→Bool) (a:ℕ):Prop:=a<N ∧ ram a=true
theorem pick_value (q D d w:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (N:ℕ):
    (pickWeight q D d w).holds v ram N ↔ chosen (q.eval v) (D.eval v) (d.eval v) (w.eval v) (readAt N ram):=by
  simp only [pickWeight,either_holds,less_value,eqv_value,Rel.holds,W_value,Term.eval,chosen,readAt]

def operation (q D h p m c w a:Term k):Rel k:=
  let d:=h.minus (.constant 1)
  let lower:=Rel.and (leq q a) (.and (less a (R q d)) (.read a))
  let parent:=cells q d p m (one c) a
  let child:=cells q h (p.minus (w.times c)) (m.minus c) (.constant 0) a
  .or lower (either (.and (less d D) (leq c m))
    (either (leq (w.times c) p) (.or (eqv a (one h)) (.or parent child)) (.or (eqv a h) parent))
    (eqv a d))
theorem operation_value (q D h p m c w a:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (N:ℕ):
    (operation q D h p m c w a).holds v ram N ↔
    action (q.eval v) (D.eval v) (h.eval v) ⟨p.eval v,m.eval v,c.eval v⟩ (w.eval v) (a.eval v) (readAt N ram):=by
  simp only [operation,Rel.holds,leq_value,less_value,R_value,either_holds,cells_value,eqv_value,
    one,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,action,readAt]

def body (q D h p m c w a:Term k):Rel k:=
  let d:=h.minus (.constant 1)
  .and (less (.constant 0) h) (.and (.read h) (.and (.read (F q d 0 p)) (.and (.read (F q d 1 m))
    (.and (.read (F q d 2 c)) (.and (pickWeight q D d w) (operation q D h p m c w a))))))
def rule:Rel 3:=
  .or (.and (.read (.constant 0)) (.read (.var 2)))
    (.ex (.var 1) (.ex (.var 1) (.ex (.var 1) (.ex (.var 1) (.ex (.var 1)
      (body (.var 1) (.var 0) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 2)))))))
def env (D q:ℕ):Fin 2→ℕ:=![D,q]
def volume:Term 2:=R (.var 1) (.var 1)
theorem volume_eval (D q:ℕ):volume.eval (env D q)=size q:=by rw [volume,R_value];rfl

def active (q D h p m c w a:ℕ) (old:ℕ→Prop):Prop:=
  0<h ∧ old h ∧ old (Bank.field q (h-1) 0 p) ∧ old (Bank.field q (h-1) 1 m) ∧
    old (Bank.field q (h-1) 2 c) ∧ chosen q D (h-1) w old ∧ action q D h ⟨p,m,c⟩ w a old
theorem body_value (q D h p m c w a:Term k) (v:Fin k→ℕ) (ram:ℤ→Bool) (N:ℕ):
    (body q D h p m c w a).holds v ram N ↔
      active (q.eval v) (D.eval v) (h.eval v) (p.eval v) (m.eval v) (c.eval v) (w.eval v) (a.eval v) (readAt N ram):=by
  simp only [body,Rel.holds,less_value,F_value,pick_value,operation_value,Term.minus,Term.eval,Bin.eval,active,readAt]

private theorem env3 (D q a:ℕ):extend (![D,q]:Fin 2→ℕ) a=![D,q,a]:=by
  funext i;fin_cases i <;>rfl

private theorem env4 (D q a h:ℕ):extend (![D,q,a]:Fin 3→ℕ) h=![D,q,a,h]:=by
  funext i;fin_cases i <;>rfl

private theorem env5 (D q a h p:ℕ):extend (![D,q,a,h]:Fin 4→ℕ) p=![D,q,a,h,p]:=by
  funext i;fin_cases i <;>rfl

private theorem env6 (D q a h p m:ℕ):extend (![D,q,a,h,p]:Fin 5→ℕ) m=![D,q,a,h,p,m]:=by
  funext i;fin_cases i <;>rfl

private theorem env7 (D q a h p m c:ℕ):extend (![D,q,a,h,p,m]:Fin 6→ℕ) c=![D,q,a,h,p,m,c]:=by
  funext i;fin_cases i <;>rfl

private theorem env8 (D q a h p m c w:ℕ):extend (![D,q,a,h,p,m,c]:Fin 7→ℕ) w=![D,q,a,h,p,m,c,w]:=by
  funext i;fin_cases i <;>rfl

theorem rule_value (D q a:ℕ) (ram:ℤ→Bool) (N:ℕ):
    rule.holds (extend (env D q) a) ram N ↔ transition q D (readAt N ram) a:=by
  simp only [rule,Rel.holds,body_value,env,env3,env4,env5,env6,env7,env8,Term.eval]
  rfl

end Paper7.NativeDfsBudget.Micro
#print axioms Paper7.NativeDfsBudget.Micro.rule_value
