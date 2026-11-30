import Paper7.WordMultiTapeComposition

namespace Paper7.WordSimulation.MultiTape.Preset
variable {k B : ℕ}

def paint (words : Fin k→Option (Fin B→Bool)) (C : Config 1 k B) : Config 1 k B :=
  ⟨fun _=>true,C.head,fun i z h=>if z=C.head i then
    (words i).getD (C.tape i z) h else C.tape i z h⟩

def command (words : Fin k→Option (Fin B→Bool)) (v : Query 1 k B→Bool) : Option (Action 1 k B) :=
  if v (.inl 0) then none else some ⟨fun _=>true,
    fun i=>(words i).getD (fun h=>v (.inr (i,h))),fun _=>1⟩

def machine (words : Fin k→Option (Fin B→Bool)) : Machine 1 k B :=
  ⟨Vector.ofFn (fun i=>command words (decodeKey i))⟩

theorem fetched (words : Fin k→Option (Fin B→Bool)) (C : Config 1 k B) :
    (machine words).table[code (read C)]=command words (read C) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn,decode_code]

theorem one (words : Fin k→Option (Fin B→Bool)) (C : Config 1 k B) (start : C.register 0=false) :
    step (machine words) C=paint words C := by
  unfold step result
  rw [fetched]
  simp only [command,read,Sum.elim_inl,start,Bool.false_eq_true,↓reduceIte,Option.getD_some]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change C.head i+displacement 1=C.head i
    simp [displacement]
  · funext i z h
    change (if z=C.head i then (words i).getD (fun h=>C.tape i (C.head i) h) h else C.tape i z h)=_
    by_cases eq:z=C.head i <;> simp [eq]

theorem stopped (words : Fin k→Option (Fin B→Bool)) (C : Config 1 k B) :
    (machine words).table[code (read (paint words C))]=none := by
  rw [fetched]
  rfl

#print axioms one
#print axioms stopped
end Paper7.WordSimulation.MultiTape.Preset
