import Paper7.WordMultiTapeCursors

namespace Paper7.WordSimulation.MultiTape.Cursors
variable {Q X Z : Type} {q k b : ℕ}

def haltMachine (M : Driver Q X Z q k b) (stop : Q→(Fin k→X)→Bool) : Machine q (k+1) b :=
  ⟨Vector.ofFn (fun i=>let v:=decodeKey i
    if stop (M.register.get (v ∘ Sum.inl))
      (fun j=>M.letter.get (fun h=>v (.inr (j.castSucc,h)))) then none
    else some (command M v))⟩

theorem halt_table (M : Driver Q X Z q k b) (stop : Q→(Fin k→X)→Bool)
    (f : Fin k→ℤ→X) (s : State Q Z k) :
    (haltMachine M stop).table[code (read (frame M f s))]=
      if stop s.mode (fun i=>f i (s.heads i)) then none else some (command M (read (frame M f s))) := by
  change (Vector.ofFn _)[(code (read (frame M f s))).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  dsimp only
  have ctrl:M.register.get (read (frame M f s) ∘ Sum.inl)=s.mode:=M.register.exact s.mode
  have symbols:(fun j=>M.letter.get (fun h=>read (frame M f s) (.inr (j.castSucc,h))))=
      (fun j=>f j (s.heads j)):=by
    funext j
    simpa only [read,frame,Sum.elim_inr,Fin.lastCases_castSucc] using M.letter.exact (f j (s.heads j))
  rw [ctrl,symbols]

theorem active_one (M : Driver Q X Z q k b) (stop : Q→(Fin k→X)→Bool)
    (f : Fin k→ℤ→X) (s : State Q Z k)
    (active : stop s.mode (fun i=>f i (s.heads i))=false) :
    step (haltMachine M stop) (frame M f s)=
      frame M f (advance s (M.transition s.mode (fun i=>f i (s.heads i)))) := by
  have table:(machine M).table[code (read (frame M f s))]=some (command M (read (frame M f s))):=by
    change (Vector.ofFn _)[(code (read (frame M f s))).val]=_
    rw [Vector.getElem_ofFn,decode_code]
  have eq:step (haltMachine M stop) (frame M f s)=step (machine M) (frame M f s):=by
    unfold step result
    rw [halt_table,active,table]
    rfl
  rw [eq,one]

theorem inactive (M : Driver Q X Z q k b) (stop : Q→(Fin k→X)→Bool)
    (f : Fin k→ℤ→X) (s : State Q Z k)
    (done : stop s.mode (fun i=>f i (s.heads i))=true) :
    (haltMachine M stop).table[code (read (frame M f s))]=none := by
  rw [halt_table,done]
  rfl

#print axioms active_one
#print axioms inactive
end Paper7.WordSimulation.MultiTape.Cursors
