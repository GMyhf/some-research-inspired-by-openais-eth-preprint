import Paper7.QuantumFairPhysicalHook

namespace Paper7.QuantumFairPhysical
open WordSimulation.MultiTape
theorem observed_zero (p:Fin k) (r:Mode q) (m:Fin k→ℤ→Fin 2→Bool) (off:ℕ):
    (placed p r 0 m off).observe=fun i=>m i 0:=by funext i;simp [placed,State.observe]
theorem at_pin (p:Fin k) (r:Mode q) (m:Fin k→ℤ→Fin 2→Bool) (z:ℤ) (off:ℕ):
    (placed p r z m off).observe p=m p z:=by simp [State.observe,placed]
theorem start_round (M:WordSimulation.MultiTape.Machine q k 2) (p:Fin k) (resume r:Fin q→Bool)
    (m:Fin k→ℤ→Fin 2→Bool) (off:ℕ) (bits:ℕ→Bool)
    (halt:M.table[code (Sum.elim r (fun i:Fin k×Fin 2=>m i.1 0 i.2))]=none):
    tick (cycling M p resume) bits (placed p (.inl r) 0 m off)=placed p (.inr .one) 1 m off:=by
  let c:=placed p (.inl r) 0 m off
  have cmd:(cycling M p resume).transition c.control c.observe=.deterministic (action p (.inr .one) 2 none c.observe):=by
    change (cycling M p resume).transition (.inl r) c.observe=_
    rw [show c.observe=fun i=>m i 0 from observed_zero ..]
    simp only [cycling,extended,halt,leave]
  change tick _ _ c=_;rw [tick,cmd]
  exact (step_action p (.inl r) (.inr .one) 0 m off off 2 none).trans (by rw [no_paint];rfl)
theorem inspected (M:WordSimulation.MultiTape.Machine q k 2) (p:Fin k) (resume r:Fin q→Bool)
    (m:Fin k→ℤ→Fin 2→Bool) (off:ℕ) (bits:ℕ→Bool)
    (halt:M.table[code (Sum.elim r (fun i:Fin k×Fin 2=>m i.1 0 i.2))]=none):
    trace (cycling M p resume) bits (placed p (.inl r) 0 m off) 3=placed p (.inr .test) 3 m off:=by
  have a:=start_round M p resume r m off bits halt
  have b:=local_ M p resume .one (.inr .two) 2 none 1 m off bits rfl
  have c:=local_ M p resume .two (.inr .test) 2 none 2 m off bits rfl
  rw [no_paint] at b c
  change tick _ _ (tick _ _ (tick _ _ (placed p (.inl r) 0 m off)))=_
  rw [a,b]
  exact c
theorem coin_step (M:WordSimulation.MultiTape.Machine q k 2) (p:Fin k) (resume:Fin q→Bool)
    (m:Fin k→ℤ→Fin 2→Bool) (off:ℕ) (bits:ℕ→Bool) (ask:m p 3 0=false):
    tick (cycling M p resume) bits (placed p (.inr .test) 3 m off)=
      placed p (.inr .back2) 2 (field p 3 m (some (bits off))) (off+1):=by
  let c:=placed p (.inr .test:Mode q) 3 m off
  have cmd:(cycling M p resume).transition c.control c.observe=.request
      (action p (.inr .back2) 0 (some false) c.observe) (action p (.inr .back2) 0 (some true) c.observe):=by
    change (if c.observe p 0 then _ else _)=_;rw [show c.observe p=m p 3 from at_pin ..,ask];rfl
  change tick _ _ c=_;rw [tick,cmd]
  rw [show c.coinHead=off from rfl]
  cases eq:bits off
  · exact step_action p (.inr .test) (.inr .back2) 3 m off (off+1) 0 (some false)
  · exact step_action p (.inr .test) (.inr .back2) 3 m off (off+1) 0 (some true)
theorem resumed (M:WordSimulation.MultiTape.Machine q k 2) (p:Fin k) (resume r:Fin q→Bool)
    (m:Fin k→ℤ→Fin 2→Bool) (off:ℕ) (bits:ℕ→Bool)
    (halt:M.table[code (Sum.elim r (fun i:Fin k×Fin 2=>m i.1 0 i.2))]=none) (ask:m p 3 0=false):
    trace (cycling M p resume) bits (placed p (.inl r) 0 m off) 6=
      placed p (.inl resume) 0 (field p 1 (field p 3 m (some (bits off))) (some false)) (off+1):=by
  let m':=field p 3 m (some (bits off))
  have a:=inspected M p resume r m off bits halt
  have b:=coin_step M p resume m off bits ask
  have c:=local_ M p resume .back2 (.inr .back1) 0 none 2 m' (off+1) bits rfl
  have d:=local_ M p resume .back1 (.inl resume) 0 (some false) 1 m' (off+1) bits rfl
  rw [no_paint] at c
  change tick _ _ (tick _ _ (tick _ _ (trace _ _ _ 3)))=_
  rw [a,b]
  rw [c];exact d
theorem ended (M:WordSimulation.MultiTape.Machine q k 2) (p:Fin k) (resume r:Fin q→Bool)
    (m:Fin k→ℤ→Fin 2→Bool) (off:ℕ) (bits:ℕ→Bool)
    (halt:M.table[code (Sum.elim r (fun i:Fin k×Fin 2=>m i.1 0 i.2))]=none) (done_:m p 3 0=true):
    trace (cycling M p resume) bits (placed p (.inl r) 0 m off) 6=placed p (.inr .done_) 0 m off:=by
  have a:=inspected M p resume r m off bits halt
  have b:=local_ M p resume .test (.inr .final2) 0 none 3 m off bits (by
    change (if (placed p (.inr .test:Mode q) 3 m off).observe p 0 then _ else _)=_;rw [at_pin,done_];rfl)
  have c:=local_ M p resume .final2 (.inr .final1) 0 none 2 m off bits rfl
  have d:=local_ M p resume .final1 (.inr .done_) 0 none 1 m off bits rfl
  rw [no_paint] at b c d
  change tick _ _ (tick _ _ (tick _ _ (trace _ _ _ 3)))=_
  rw [a,b]
  change tick _ _ (tick _ _ (placed p _ 2 _ _))=_
  rw [c];exact d
#print axioms resumed
#print axioms ended
end Paper7.QuantumFairPhysical
