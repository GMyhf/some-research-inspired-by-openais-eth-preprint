import Paper7.CircuitLanguagePhysicalOutputs

/-! Compile a finite-control program with named physical tapes to the
ordinary binary-track model. Each local event is exactly one table
transition, including writes and independent signed head motions. -/
namespace Paper7.CircuitLanguages.Preparation.FiniteControl
open WordSimulation.MultiTape Relativized.Counter
variable {I : Type} {p q k : ℕ}

structure Store (I : Type) where
  head : I→ℤ
  tape : I→ℤ→Fin 2→Bool
structure State (I : Type) (p q : ℕ) where
  pc : Fin (p+1)
  regs : Fin q→Bool
  mem : Store I
structure Event (I : Type) (p q : ℕ) where
  pc : Fin (p+1)
  regs : Fin q→Bool
  writes : I→Fin 2→Bool
  motions : I→Fin 3

abbrev Program (I : Type) (p q : ℕ) := Fin (p+1)→(Fin q→Bool)→(I→Fin 2→Bool)→Option (Event I p q)
def scanned (s : Store I) (i : I) := s.tape i (s.head i)
def operate (s : Store I) (e : Event I p q) : State I p q :=
  ⟨e.pc,e.regs,fun i=>s.head i+displacement (e.motions i),
   fun i z b=>if z=s.head i then e.writes i b else s.tape i z b⟩
def registers (pc : Fin (p+1)) (r : Fin q→Bool) : Fin (p+1+q)→Bool := Fin.addCases (fun i=>decide (i=pc)) r
def phase (v : Fin (p+1+q)→Bool) : Fin (p+1) :=
  ((List.finRange (p+1)).find? (fun i=>v (i.castAdd q))).getD 0

theorem phase_exact (pc : Fin (p+1)) (r : Fin q→Bool) : phase (registers pc r)=pc := by
  have f : (fun i : Fin (p+1)=>registers pc r (i.castAdd q))=fun i=>decide (i=pc) := by
    funext i;simp [registers]
  rw [phase,f]
  have found : (List.finRange (p+1)).find? (fun i=>decide (i=pc))=some pc := by
    cases eq : (List.finRange (p+1)).find? (fun i=>decide (i=pc)) with
    | none=>have impossible:=List.find?_eq_none.mp eq pc (List.mem_finRange pc);simp at impossible
    | some j=>have ok:=List.find?_some eq;simpa using ok
  simp [found]

def placed (T : I ≃ Fin k) (s : State I p q) : Config (p+1+q) k 2 :=
  ⟨registers s.pc s.regs,fun i=>s.mem.head (T.symm i),fun i=>s.mem.tape (T.symm i)⟩
def action (T : I ≃ Fin k) (e : Event I p q) : Action (p+1+q) k 2 :=
  ⟨registers e.pc e.regs,fun i=>e.writes (T.symm i),fun i=>e.motions (T.symm i)⟩
def fetch (T : I ≃ Fin k) (P : Program I p q) (v : Query (p+1+q) k 2→Bool) :=
  (P (phase (v ∘ Sum.inl)) (fun i=>v (.inl (Fin.natAdd (p+1) i))) (fun i b=>v (.inr (T i,b)))).map (action T)
def machine (T : I ≃ Fin k) (P : Program I p q) : WordSimulation.MultiTape.Machine (p+1+q) k 2 :=
  ⟨Vector.ofFn (fun i=>fetch T P (decodeKey i))⟩
theorem fetched (T : I ≃ Fin k) (P : Program I p q) (s : State I p q) :
    (machine T P).table[code (read (placed T s))]=(P s.pc s.regs (scanned s.mem)).map (action T) := by
  change (Vector.ofFn _)[(code (read (placed T s))).val]=_
  rw [Vector.getElem_ofFn,decode_code]
  change (P (phase (registers s.pc s.regs)) (fun i=>registers s.pc s.regs (Fin.natAdd (p+1) i))
    (fun i b=>s.mem.tape (T.symm (T i)) (s.mem.head (T.symm (T i))) b)).map (action T)=_
  rw [phase_exact]
  simp [registers]
  rfl

theorem one (T : I ≃ Fin k) (P : Program I p q) {s : State I p q} {e : Event I p q}
    (go : P s.pc s.regs (scanned s.mem)=some e) :
    step (machine T P) (placed T s)=placed T (operate s.mem e) := by
  unfold step result
  rw [fetched,go]
  rfl

theorem stopped (T : I ≃ Fin k) (P : Program I p q) (s : State I p q) :
    (machine T P).table[code (read (placed T s))]=none ↔ P s.pc s.regs (scanned s.mem)=none := by
  rw [fetched];simp

end Paper7.CircuitLanguages.Preparation.FiniteControl
#print axioms Paper7.CircuitLanguages.Preparation.FiniteControl.one
