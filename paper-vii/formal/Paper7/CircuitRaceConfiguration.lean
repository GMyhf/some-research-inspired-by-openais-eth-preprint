import Paper7.CircuitRaceTape

/-! A complete finite file for each fixed ordinary multitape machine.
The transition printer reads exactly its actual register and head bits;
the chosen table action is not an input, certificate, or advice. -/
noncomputable section
namespace Paper7.CircuitRace
open NativeDfsControl.Files NativeDfsLeaf.MaskFile
open WordSimulation.MultiTape CircuitLanguages ReductionLanguages

def glyph (a:Cell) (b:Fin 2):Bool := if b=0 then a.2 else a.1
def ofGlyph (f:Fin 2→Bool):Cell := (f 1,f 0)
theorem glyph_inverse (f:Fin 2→Bool):glyph (ofGlyph f)=f:=by
  funext b;fin_cases b <;>rfl

structure Configuration (q k:ℕ) where
  regs:Fin q→Bool
  tapes:Fin k→Tape

def Configuration.file (s:Configuration q k):Word :=
  pair (List.ofFn s.regs) (words (fun i=>(s.tapes i).file))

def Configuration.query (s:Configuration q k):Query q k 2→Bool :=
  Sum.elim s.regs (fun z=>glyph (s.tapes z.1).now z.2)

def Configuration.perform (s:Configuration q k) (a:Action q k 2):Configuration q k :=
  ⟨a.register,fun i=>(s.tapes i).update (ofGlyph (a.write i)) (a.move i)⟩

def Configuration.choice (D:Decider) (s:Configuration D.q D.k):Option (Action D.q D.k 2) :=
  D.machine.table[code s.query]

def Configuration.next (D:Decider) (s:Configuration D.q D.k):Configuration D.q D.k :=
  (s.choice D).elim s (s.perform)

def Configuration.done (D:Decider) (s:Configuration D.q D.k):Bool := (s.choice D).isNone

def Represents (C:Config q k 2) (s:Configuration q k):Prop :=
  C.register=s.regs ∧ ∀i z b,C.tape i (C.head i+z) b=glyph ((s.tapes i).at z) b

theorem Represents.read {C:Config q k 2} {s:Configuration q k} (h:Represents C s):
    WordSimulation.MultiTape.read C=s.query:=by
  funext j;rcases j with i|⟨i,b⟩
  · exact congrFun h.1 i
  · simpa only [Int.add_zero] using h.2 i 0 b

theorem Represents.perform {C:Config q k 2} {s:Configuration q k} (h:Represents C s) (a:Action q k 2):
    Represents (applyAction a C) (s.perform a):=by
  refine ⟨rfl,?_⟩;intro i z b
  change (if C.head i+displacement (a.move i)+z=C.head i then a.write i b else
    C.tape i (C.head i+displacement (a.move i)+z) b)=
      glyph (((s.tapes i).update (ofGlyph (a.write i)) (a.move i)).at z) b
  rw [Tape.at_update]
  have posEq:C.head i+displacement (a.move i)+z=C.head i+(z+displacement (a.move i)):=by ring
  rw [posEq]
  by_cases zero:z+displacement (a.move i)=0
  · rw [if_pos zero,zero,Int.add_zero,if_pos rfl,glyph_inverse]
  · rw [if_neg zero,if_neg (by omega)]
    exact h.2 i _ b

theorem Represents.next (D:Decider) {C:Config D.q D.k 2} {s:Configuration D.q D.k}
    (h:Represents C s):Represents (step D.machine C) (s.next D):=by
  have eq:D.machine.table[code (WordSimulation.MultiTape.read C)]=s.choice D:=congrArg (fun v:Query D.q D.k 2→Bool=>D.machine.table.get (code v)) h.read
  cases a:s.choice D with
  | none=>
    have stop:D.machine.table[code (WordSimulation.MultiTape.read C)]=none:=eq.trans a
    rw [halted _ _ stop,Configuration.next,a,Option.elim_none];exact h
  | some v=>
    rw [step,result,eq,a,Option.getD_some,Configuration.next,a,Option.elim_some]
    exact h.perform v

theorem Represents.done (D:Decider) {C:Config D.q D.k 2} {s:Configuration D.q D.k}
    (h:Represents C s):s.done D=true ↔ D.stopped C:=by
  unfold Configuration.done Configuration.choice Decider.stopped
  simp only [h.read,Option.isNone_iff_eq_none]

theorem Configuration.tape_file (i:Fin k):
    Prints (Configuration.file (q:=q) (k:=k)) (fun s=>(s.tapes i).file):=
  (copy Configuration.file).second.then_ (words_read (fun s:Configuration q k=>fun j=>(s.tapes j).file) i)

theorem Configuration.query_file (i:Query q k 2):
    Prints (Configuration.file (q:=q) (k:=k)) (fun s=>[s.query i]):=by
  rcases i with i|⟨i,b⟩
  · exact (copy Configuration.file).first.then_ (bit_read Configuration.regs i)
  · have read:Prints Configuration.file (fun s=>cell (s.tapes i).now):=
      (Configuration.tape_file i).then_ (Tape.now_file.reindex (fun s:Configuration q k=>s.tapes i))
    fin_cases b
    · exact read.then_ ((dropOne _ _).then_ (takeBit _ _))
    · exact read.then_ (takeBit _ _)

theorem Configuration.perform_file (a:Action q k 2):
    Prints Configuration.file (fun s=>(s.perform a).file):=by
  apply (constant Configuration.file (List.ofFn a.register)).both
  apply words_write
  intro i
  exact (Configuration.tape_file i).then_
    ((Tape.update_file (ofGlyph (a.write i)) (a.move i)).reindex (fun s:Configuration q k=>s.tapes i))

theorem Configuration.next_file (D:Decider):
    Prints Configuration.file (fun s:Configuration D.q D.k=>(s.next D).file):=by
  let f:(Fin (D.q+D.k*2)→Bool)→Configuration D.q D.k→Word:=fun v s=>
    ((D.machine.table[code (v ∘ queryCode D.q D.k 2)]).elim s s.perform).file
  have h:=finite_choice Configuration.file (fun s=>s.query ∘ (queryCode D.q D.k 2).symm) f
    (fun i=>Configuration.query_file ((queryCode D.q D.k 2).symm i)) (by
      intro v;dsimp only [f]
      cases op:D.machine.table[code (v ∘ queryCode D.q D.k 2)] with
      | none=>exact copy Configuration.file
      | some action=>exact Configuration.perform_file action)
  apply h.congr;intro s
  have e:(s.query ∘ (queryCode D.q D.k 2).symm) ∘ queryCode D.q D.k 2=s.query:=by
    funext j;simp only [Function.comp_apply,Equiv.symm_apply_apply]
  dsimp only [f];rw [e];rfl

theorem Configuration.done_file (D:Decider):
    Prints Configuration.file (fun s:Configuration D.q D.k=>[s.done D]):=by
  let f:(Fin (D.q+D.k*2)→Bool)→Configuration D.q D.k→Word:=fun v _=>
    [(D.machine.table[code (v ∘ queryCode D.q D.k 2)]).isNone]
  have h:=finite_choice Configuration.file (fun s=>s.query ∘ (queryCode D.q D.k 2).symm) f
    (fun i=>Configuration.query_file ((queryCode D.q D.k 2).symm i))
    (fun v=>constant Configuration.file [(D.machine.table[code (v ∘ queryCode D.q D.k 2)]).isNone])
  apply h.congr;intro s
  have e:(s.query ∘ (queryCode D.q D.k 2).symm) ∘ queryCode D.q D.k 2=s.query:=by
    funext j;simp only [Function.comp_apply,Equiv.symm_apply_apply]
  dsimp only [f];rw [e];rfl

end Paper7.CircuitRace
#print axioms Paper7.CircuitRace.Represents.next
#print axioms Paper7.CircuitRace.Configuration.next_file
#print axioms Paper7.CircuitRace.Configuration.done_file
