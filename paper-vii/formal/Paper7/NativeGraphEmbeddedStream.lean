import Paper7.NativeGraphLayoutFile
import Paper7.NativeFamilySubcall

/-! Read a bounded local printer inside a larger physical machine.
Every local address is translated to its real offset, every loop is
clipped to its own measured bound, and all parameter substitutions
commute with the actual byte stream. -/
namespace Paper7.NativeGraphEmbed
open NativePhysicalSlots.Stream WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation
attribute [local instance] Classical.propDecidable

def move:{k:ℕ}→Rel k→Term k→Rel k
  | _,.pure_ t,_=>.pure_ t
  | _,.read t,b=>.read (b.plus t)
  | _,.not p,b=>.not (move p b)
  | _,.and p q,b=>.and (move p b) (move q b)
  | _,.or p q,b=>.or (move p b) (move q b)
  | _,.ex n p,b=>.ex n (move p b.up)

theorem moved (p:Rel k) (b:Term k) (v:Fin k→ℕ) (m s:ℤ→Bool) (C H:ℕ)
    (cap:H=b.eval v+C) (bytes:∀j:ℕ,j<C→m (b.eval v+j:ℕ)=s j):
    (move p b).holds v m H↔p.holds v s C:=by
  induction p with
  | pure_ t=>rfl
  | read t=>
    change (b.eval v+t.eval v<H∧m (b.eval v+t.eval v:ℕ)=true)↔t.eval v<C∧s (t.eval v)=true
    by_cases small:t.eval v<C
    · rw [bytes _ small,and_iff_right small,and_iff_right (by omega)]
    · exact iff_of_false (fun yes=>small (by omega)) (fun yes=>small yes.1)
  | not p ih=>exact not_congr (ih b v cap bytes)
  | and p q hp hq=>exact and_congr (hp b v cap bytes) (hq b v cap bytes)
  | or p q hp hq=>exact or_congr (hp b v cap bytes) (hq b v cap bytes)
  | ex n p ih=>
    change (∃j<n.eval v,(move p b.up).holds (extend v j) m H)↔_
    apply exists_congr;intro j;apply and_congr_right;intro _
    exact ih b.up (extend v j) (by rwa [Term.lifted]) (by rwa [Term.lifted])

def placeRel (p:Rel k) (args:Fin k→Term d) (b:Term d):Rel d:=move (p.pull args) b
theorem relocated (p:Rel k) (args:Fin k→Term d) (b:Term d) (v:Fin d→ℕ) (m s:ℤ→Bool) (C H:ℕ)
    (cap:H=b.eval v+C) (bytes:∀j:ℕ,j<C→m (b.eval v+j:ℕ)=s j):
    (placeRel p args b).holds v m H↔p.holds (Family.Window.args args v) s C:=(moved _ _ _ _ _ _ _ cap bytes).trans (Rel.pulled ..)

def place:{k d:ℕ}→Plan k→(Fin k→Term d)→Term d→Term d→Plan d
  | _,_,.bit p q,args,b,_=>.bit (placeRel p args b) (placeRel q args b)
  | _,_,.seq p q,args,b,U=>.seq (place p args b U) (place q args b U)
  | _,_,.guard_ c p,args,b,U=>.guard_ (placeRel c args b) (place p args b U)
  | _,_,.loop p,args,b,U=>times U (place p (Family.Window.raise args) b.up U.up)

theorem printed (p:Plan k) (args:Fin k→Term d) (b U:Term d) (v:Fin d→ℕ) (m s:ℤ→Bool) (C H total:ℕ)
    (cap:H=b.eval v+C) (bytes:∀j:ℕ,j<C→m (b.eval v+j:ℕ)=s j) (room:U.eval v≤total):
    text_ total m H (place p args b U) v=text_ (U.eval v) s C p (Family.Window.args args v):=by
  induction p generalizing d with
  | bit en value=>simp only [place,text_,relocated _ _ _ _ _ _ _ _ cap bytes]
  | seq p q hp hq=>exact congrArg₂ List.append (hp args b U v cap bytes room) (hq args b U v cap bytes room)
  | guard_ c p ih=>simp only [place,text_,relocated _ _ _ _ _ _ _ _ cap bytes,ih args b U v cap bytes room]
  | loop p ih=>
    rw [place,repeat_ _ _ _ _ _ _ room];apply List.flatMap_congr;intro j _
    have h:=ih (Family.Window.raise args) b.up U.up (extend v j)
    simp only [Term.lifted,Family.Window.raise_value] at h
    exact h cap bytes room

end Paper7.NativeGraphEmbed
#print axioms Paper7.NativeGraphEmbed.printed
