import Paper7.WordMultiTapeOpcodeHandoff

/-! Reuse the freshly printed physical cells as the executed instruction
tape. The three phases explicitly price record expansion, unit-speed
rewind, and evaluation, including variable-length circuit output. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter RecordSource

def jobs {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (P : List (O×O)) :=
  RecordSource.records (materialize c p b (pairOrder P)) (targets (b+c.gates) P.length)

theorem jobs_code {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (P : List (O×O)) :
    (jobs c p b P).flatMap instructions=masked c p b P := expands _ _

def compiledRun (xs : List Fetch) (mem : ℤ→Bool) :=
  run Guarded.machine (Printer.handoff (Printer.recovered xs) mem) (xs.flatMap instructions).length

def phases (xs : List Fetch) :=
  (xs.map ticks).sum+(xs.flatMap instructions).length+(xs.flatMap instructions).length

theorem phase_bound (xs : List Fetch) : phases xs≤6*(xs.flatMap instructions).length := by
  have H:=(Printer.relative_cost xs).2
  unfold phases
  omega

structure Output (C : Config 3 3 5) (out : List Bool) : Prop where
  length : C.head 2=out.length
  bit (j : Fin out.length) : C.tape 2 j.val 0=out.get j

theorem from_physical (xs : List Fetch) (mem : ℤ→Bool) (out : List Bool)
    (verified : Printed (xs.flatMap instructions) mem out) : Output (compiledRun xs mem) out := by
  unfold compiledRun
  rw [Printer.reused]
  exact ⟨verified.2.2.1,verified.2.2.2⟩

theorem gate_records {I O : Type} (c : Block I O) (p : I→Sig) (b : ℕ) (fit : ∀i,(p i).cell<b)
    (P : List (O×O)) (mem : ℤ→Bool) :
    let xs:=jobs c p b P
    let k:=P.length+P.length
    let A:=b+c.gates+k
    Output (compiledRun xs mem) (outputBits P (c.run (fun i=>sample mem (p i)))) ∧
    phases xs≤6*((c.gates+k)*(6*A+3)+P.length*(4*A+2)) := by
  refine ⟨?_,?_⟩
  · apply from_physical
    rw [jobs_code]
    exact masked_value c p b fit P mem
  · have bound:=phase_bound (jobs c p b P)
    rw [jobs_code] at bound
    exact bound.trans (Nat.mul_le_mul_left 6 (masked_cost c p b fit P))

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.gate_records
