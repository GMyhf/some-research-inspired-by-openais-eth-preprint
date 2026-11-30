import Paper7.QuantumFairPhysicalTable

/-! A fixed six-transition head movement reads a real terminal tag. On
a live request it writes exactly one fair bit into the saved standard
state, clears the stop bit and restores the head to the origin. -/
namespace Paper7.QuantumFairPhysical
open WordSimulation.MultiTape
inductive Hook where | one | two | test | back2 | back1 | final2 | final1 | done_ deriving DecidableEq, Fintype
abbrev Mode (q:ℕ):=(Fin q→Bool)⊕Hook
def field (p:Fin k) (z:ℤ) (m:Fin k→ℤ→Fin 2→Bool) (write:Option Bool):Fin k→ℤ→Fin 2→Bool:=
  fun i t b=>if i=p ∧ t=z ∧ b=0 then write.getD (m i t b) else m i t b
def placed (p:Fin k) (c:Mode q) (z:ℤ) (m:Fin k→ℤ→Fin 2→Bool) (offset:ℕ):State (Mode q) k 2:=
  ⟨c,fun i=>if i=p then z else 0,m,offset⟩
def action (p:Fin k) (next:Mode q) (d:Fin 3) (w:Option Bool) (obs:Fin k→Fin 2→Bool):Operation (Mode q) k 2:=
  ⟨next,fun i b=>if i=p ∧ b=0 then w.getD (obs i b) else obs i b,fun i=>if i=p then d else 1⟩
theorem step_action (p:Fin k) (c n:Mode q) (z:ℤ) (m:Fin k→ℤ→Fin 2→Bool) (off off':ℕ) (d:Fin 3) (w:Option Bool):
    exec (action p n d w (placed p c z m off).observe) (placed p c z m off) off'=
      placed p n (z+displacement d) (field p z m w) off':=by
  unfold exec placed action State.observe
  congr 1
  · funext i;by_cases eq:i=p
    · simp [eq]
    · simp [eq,displacement]
  · funext i t b;by_cases eq:i=p
    · subst i;by_cases coord:t=z
      · subst t;simp [field]
      · simp [field,coord]
    · by_cases coord:t=0
      · subst t;simp [field,eq]
      · simp [field,eq,coord]
theorem no_paint (p:Fin k) (z:ℤ) (m:Fin k→ℤ→Fin 2→Bool):field p z m none=m:=by funext i t b;simp [field]
def leave (p:Fin k) (_:Fin q→Bool) (obs:Fin k→Fin 2→Bool):Command (Mode q) k 2:=
  .deterministic (action p (.inr .one) 2 none obs)
def hook (p:Fin k) (resume:Fin q→Bool) (h:Hook) (obs:Fin k→Fin 2→Bool):Command (Mode q) k 2:=
  match h with
  | .one=>.deterministic (action p (.inr .two) 2 none obs)
  | .two=>.deterministic (action p (.inr .test) 2 none obs)
  | .test=>if obs p 0 then .deterministic (action p (.inr .final2) 0 none obs) else
      .request (action p (.inr .back2) 0 (some false) obs) (action p (.inr .back2) 0 (some true) obs)
  | .back2=>.deterministic (action p (.inr .back1) 0 none obs)
  | .back1=>.deterministic (action p (.inl resume) 0 (some false) obs)
  | .final2=>.deterministic (action p (.inr .final1) 0 none obs)
  | .final1=>.deterministic (action p (.inr .done_) 0 none obs)
  | .done_=>.stop
def cycling (M:WordSimulation.MultiTape.Machine q k 2) (p:Fin k) (resume:Fin q→Bool):Machine (Mode q) k 2:=
  extended M (leave p) (hook p resume)
theorem local_ (M:WordSimulation.MultiTape.Machine q k 2) (p:Fin k) (resume:Fin q→Bool) (h:Hook) (next:Mode q) (d:Fin 3)
    (w:Option Bool) (z:ℤ) (m:Fin k→ℤ→Fin 2→Bool) (off:ℕ) (bits:ℕ→Bool)
    (op:let obs:=(placed p (.inr h:Mode q) z m off).observe
      hook p resume h obs=.deterministic (action p next d w obs)):
    tick (cycling M p resume) bits (placed p (.inr h:Mode q) z m off)=placed p next (z+displacement d) (field p z m w) off:=by
  have cmd:(cycling M p resume).transition (placed p (.inr h:Mode q) z m off).control (placed p (.inr h:Mode q) z m off).observe=
      .deterministic (action p next d w (placed p (.inr h:Mode q) z m off).observe):=op
  rw [tick,cmd];exact step_action ..
#print axioms step_action
end Paper7.QuantumFairPhysical
