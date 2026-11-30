import Paper7.WordMultiTapeCounterPlacement
import Paper7.WordMultiTapeCounterOutputRebase
import Paper7.WordMultiTapeEmitterTermControl

/-! Compile a finite output routine into a physical unary length
counter. A source emission becomes one increment, so the complete
translated execution takes exactly its original number of steps. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted
open MultiTape.Placement

def redirect (E : Layout h K) (dst : Fin K) : Stmt X h→Stmt Z K
  | .skip=>.skip | .inc i=>.inc (E.slot i) | .dec i=>.dec (E.slot i) | .emit _=>.inc dst
  | .seq a b=>.seq (redirect E dst a) (redirect E dst b)
  | .cond i a b=>.cond (E.slot i) (redirect E dst a) (redirect E dst b)
  | .loop i a=>.loop (E.slot i) (redirect E dst a)

def state (E : Layout h K) (dst : Fin K) (bg : Store Z K) (s : Store X h):Store Z K:=
  ⟨fun i=>if i=dst then bg.reg dst+s.out.length else (E.lookup i).elim (bg.reg i) s.reg,bg.out⟩
theorem different (E : Layout h K) (dst : Fin K) (free:E.lookup dst=none) (i : Fin h):E.slot i≠dst:=by
  intro bad;rw [←bad,E.lookup_slot] at free;contradiction
theorem at_source (E : Layout h K) (dst : Fin K) (f:E.lookup dst=none) (bg : Store Z K) (s : Store X h) (i : Fin h):
    (state E dst bg s).reg (E.slot i)=s.reg i:=by simp [state,different E dst f i,E.lookup_slot]
theorem at_count (E : Layout h K) (dst : Fin K) (bg : Store Z K) (s : Store X h):
    (state E dst bg s).reg dst=bg.reg dst+s.out.length:=by simp [state]

theorem update_reg (E : Layout h K) (dst : Fin K) (f:E.lookup dst=none) (bg : Store Z K)
    (s : Store X h) (i : Fin h) (v : ℕ):
    state E dst bg (s.set i v)=(state E dst bg s).set (E.slot i) v:=by
  apply Store.extensional
  · intro j;by_cases eq:j=dst
    · subst j;simp [state,Store.set,update,Ne.symm (different E dst f i)]
    · cases e:E.lookup j with
      | none=>
        have no:j≠E.slot i:=fun bad=>by rw [bad,E.lookup_slot] at e;contradiction
        simp [state,Store.set,update,eq,e,no]
      | some l=>
        obtain rfl:=E.slot_lookup j l e
        simp [state,Store.set,update,different E dst f l,E.lookup_slot,E.injective.eq_iff]
  · rfl

theorem append_one (E : Layout h K) (dst : Fin K) (bg : Store Z K) (s : Store X h) (x : X):
    state E dst bg {s with out:=s.out++[x]}=(state E dst bg s).set dst ((state E dst bg s).reg dst+1):=by
  apply Store.extensional
  · intro i;by_cases e:i=dst <;> simp [state,Store.set,update,e,Nat.add_assoc]
  · rfl

theorem same_time {p : Stmt X h} {s t : Store X h} (run_:Does p s n t) (E : Layout h K) (dst : Fin K)
    (free:E.lookup dst=none) (bg : Store Z K):Does (redirect E dst p) (state E dst bg s) n (state E dst bg t):=by
  induction run_ with
  | skip s=>exact Does.skip _
  | inc s i=>
    change Does (.inc (E.slot i)) _ 1 (state E dst bg (s.set i (s.reg i+1)))
    rw [update_reg E dst free,←at_source E dst free bg s i];exact Does.inc ..
  | dec s i=>
    change Does (.dec (E.slot i)) _ 1 (state E dst bg (s.set i (s.reg i-1)))
    rw [update_reg E dst free,←at_source E dst free bg s i];exact Does.dec ..
  | emit s x=>rw [append_one];exact Does.inc ..
  | seq _ _ ar br=>exact Does.seq ar br
  | yes z _ ih=>exact Does.yes ((at_source E dst free ..).trans z) ih
  | no nz _ ih=>exact Does.no (fun eq=>nz ((at_source E dst free ..).symm.trans eq)) ih
  | stop z=>exact Does.stop ((at_source E dst free ..).trans z)
  | again nz _ _ ih jh=>exact Does.again (fun eq=>nz ((at_source E dst free ..).symm.trans eq)) ih jh

def original (E : Layout h K) (bg : Store Z K):Store X h:=⟨bg.reg ∘ E.slot,[]⟩
theorem restored (E : Layout h K) (dst : Fin K) (bg : Store Z K) (xs : List X):
    state E dst bg (write (original E bg) xs)=bg.set dst (bg.reg dst+xs.length):=by
  apply Store.extensional
  · intro i;by_cases e:i=dst
    · simp [state,write,original,Store.set,update,e]
    · cases he:E.lookup i with
      | none=>simp [state,write,original,Store.set,update,e,he]
      | some j=>simp [state,write,original,Store.set,update,e,he,E.slot_lookup i j he]
  · rfl
theorem fresh (E : Layout h K) (dst : Fin K) (bg : Store Z K):state E dst bg (original E bg : Store X h)=bg:=by
  have end_:=restored E dst bg ([]:List X)
  change state E dst bg (original E bg : Store X h)=bg.set dst (bg.reg dst+0) at end_
  apply end_.trans;apply Store.extensional
  · intro i;by_cases h:i=dst <;>simp [Store.set,update,h]
  · rfl

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.Counted.same_time
