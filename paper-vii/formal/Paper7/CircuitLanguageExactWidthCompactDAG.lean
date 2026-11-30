import Paper7.CircuitOracleCompactSAT
import Paper7.CircuitEncodingCounts

/-! The fixed-width ordinary file embeds by one zero tag per gate.
The physical primary-name compressor preserves this fragment. Erasing
the ordinary tags then returns a smaller ordinary circuit with at most
two source positions per gate plus the selected output. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
open SharedCircuit Relativized Relativized.Gates Relativized.CompactWords

def addTags : {n : ℕ}→Program (CircuitEncoding.Op (Fin w)) n→Program (Gates.Op w) n
  | _,.empty=>.empty
  | _,.push p g=>.push (addTags p) (.ordinary g)
def embed (c : CircuitEncoding.Circuit (Fin w)):Gates.Circuit w:=⟨c.gates,addTags c.table,c.output⟩
def eraseGate : Gates.Op w n→CircuitEncoding.Op (Fin w) n
  | .ordinary g=>g
  | .ask _=>.constant false
def dropTags : {n : ℕ}→Program (Gates.Op w) n→Program (CircuitEncoding.Op (Fin w)) n
  | _,.empty=>.empty
  | _,.push p g=>.push (dropTags p) (eraseGate g)
def erase (c : Gates.Circuit w):CircuitEncoding.Circuit (Fin w):=⟨c.gates,dropTags c.table,c.output⟩
def named (c : CircuitEncoding.Circuit (Fin w)):=names (embed c)
def compressed (c : CircuitEncoding.Circuit (Fin w)):=erase (dense (embed c))

theorem counts_(p : Program (CircuitEncoding.Op (Fin w)) g):Coordinates.portCount (addTags p)=2*g:=by
  induction p with
  | empty=>rfl
  | push p op ih=>change Coordinates.portCount (addTags p)+2=_;rw [ih];omega

theorem width (c : CircuitEncoding.Circuit (Fin w)):(named c).length≤2*c.gates+1:=by
  have cap:=((equivalent (embed c)).length_eq).trans_le (Coordinates.dict_fit (embed c))
  change (named c).length≤Coordinates.portCount (addTags c.table)+1 at cap
  rwa [counts_] at cap

theorem add_value (p : Program (CircuitEncoding.Op (Fin w)) n) (x : Fin w→Bool) (A : Word→Bool):
    (addTags p).run (Gates.Op.value A x)=p.run (CircuitEncoding.Op.value x):=by
  induction p with
  | empty=>rfl
  | push p g ih=>simp only [addTags,Program.run,Gates.Op.value,ih]
theorem embed_value (c : CircuitEncoding.Circuit (Fin w)) (A : Word→Bool) (x : Fin w→Bool):(embed c).value A x=c.eval x:=by
  change Sum.elim x ((addTags c.table).run (Gates.Op.value A x)) c.output=_
  rw [add_value];rfl

theorem ordinary_rename (D : List (Fin w)) (p : Program (CircuitEncoding.Op (Fin w)) n)
    (used : ∀i∈Coordinates.allNames (addTags p),i∈D):
    addTags (dropTags (Coordinates.table D (addTags p) used))=Coordinates.table D (addTags p) used:=by
  induction p with
  | empty=>rfl
  | push p g ih=>simp only [addTags,Coordinates.table,dropTags,Coordinates.gate,eraseGate,ih]

theorem retains (c : CircuitEncoding.Circuit (Fin w)):embed (compressed c)=dense (embed c):=by
  let C:=dense (embed c)
  change Gates.Circuit.mk C.gates (addTags (dropTags C.table)) C.output=C
  suffices same:addTags (dropTags C.table)=C.table by rw [same]
  exact ordinary_rename _ c.table _

theorem decision (c : CircuitEncoding.Circuit (Fin w)):
    (∃x,c.eval x=true)↔∃z,(compressed c).eval z=true:=by
  let A:Word→Bool:=fun _=>false
  have h:=CompactOutput.yes (embed c) A
  rw [←retains c] at h
  simpa only [embed_value] using h

theorem multiplicity (c : CircuitEncoding.Circuit (Fin w)):
    Nat.card (CircuitEncoding.accepting c)=Nat.card (CircuitEncoding.accepting (compressed c))*2^(w-(named c).length):=by
  let A:Word→Bool:=fun _=>false
  have h:=CompactWords.count (embed c) A
  rw [←retains c] at h
  simpa only [Coordinates.Accept,CircuitEncoding.accepting,embed_value,named] using h

end Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.retains
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.OrdinaryFile.multiplicity
