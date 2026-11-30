import Paper7.CircuitOracleLanguage
import Paper7.CircuitEncodingFile

/-! Shared verifier circuits over the same oracle as the solver.
An oracle gate carries its complete ordered list of constants and
wire references. General ordinary truth tables retain their syntax. -/

namespace Paper7.CircuitLanguages.Relativized.Gates
open SharedCircuit
abbrev Arg (w n : ℕ) := Bool⊕CircuitEncoding.Wire (Fin w) n

inductive Op (w n : ℕ) where
  | ordinary (g : CircuitEncoding.Op (Fin w) n)
  | ask (ports : List (Arg w n))

def line (x : Fin w→Bool) (prev : Fin n→Bool) (a : Arg w n) : Bool := a.elim id (Sum.elim x prev)

def Op.value (A : Word→Bool) (x : Fin w→Bool) (g : Op w n) (prev : Fin n→Bool) := match g with
  | .ordinary op => op.value x prev
  | .ask ports => A (ports.map (line x prev))

structure Circuit (w : ℕ) where
  gates : ℕ
  table : Program (Op w) gates
  output : CircuitEncoding.Wire (Fin w) gates

def Circuit.value (c : Circuit w) (A : Word→Bool) (x : Fin w→Bool) : Bool :=
  Sum.elim x (c.table.run (Op.value A x)) c.output

def rawPorts (x : Word) (w : ℕ) : List (Arg w 0) :=
  ((false::header x).map Sum.inl) ++ (List.finRange w).map (fun j => .inr (.inl j))

def one (x : Word) (w : ℕ) : Circuit w := ⟨1,.push .empty (.ask (rawPorts x w)),.inr 0⟩

theorem true_query (x : Word) (y : Fin w→Bool) (before : Fin 0→Bool) :
    (rawPorts x w).map (line y before)=raw x (List.ofFn y) := by
  simp only [rawPorts,List.map_append,List.map_map]
  have fixed : (line y before) ∘ (Sum.inl (β:=CircuitEncoding.Wire (Fin w) 0))=id := rfl
  have wires : (line y before) ∘ (fun j : Fin w => Sum.inr (Sum.inl j))=y := rfl
  simp [fixed,wires,raw,List.finRange]
  rfl

theorem one_gate (A : Word→Bool) (x : Word) (y : Fin w→Bool) :
    (one x w).value A y=A (raw x (List.ofFn y)) :=
  congrArg A (true_query x y _)

theorem one_decision (A : Word→Bool) (w : ℕ→ℕ) (x : ReductionLanguages.Input) :
    (∃y,(one (List.ofFn x.2) (w x.1)).value A y=true) ↔ language A w x := by
  simp [language,one_gate]

end Paper7.CircuitLanguages.Relativized.Gates
#print axioms Paper7.CircuitLanguages.Relativized.Gates.one_gate
