import Paper7.WordMultiTapePhysicalRecords

/-! The low memory bit of the physical compiled-run machine after any
finite list of Boolean RAM rows. The instruction tape is the one printed
by the public-record compiler and rewound by its real head. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter RecordSource

theorem accesses (rs : List Row) : (rs.flatMap gate).flatMap instructions=(lines rs).map Guarded.Cmd.plain := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.flatMap_cons,List.flatMap_append,gate_code,lines,List.map_append,ih]

theorem row_memory (rs : List Row) (m : ℤ→Bool) (j : ℤ) :
    (compiledRun (rs.flatMap gate) m).tape 1 j 0=rows 0 m rs j := by
  let xs:=(lines rs).map Guarded.Cmd.plain
  have live : ∀p∈xs,p≠.plain .halt:=by
    intro c h eq
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
    exact lines_live rs i hi (Guarded.Cmd.plain.inj eq)
  have segment:=Guarded.segment (Guarded.tape xs) (fresh m) xs rfl live (Guarded.from_tape xs)
  have actual:=lines_value rs (fresh m) rfl
  rw [compiledRun,Printer.reused,accesses]
  change (run Guarded.machine (Guarded.config (Guarded.tape xs) (fresh m)) xs.length).tape 1 j 0=_
  rw [segment]
  change (Guarded.eval xs (fresh m)).mem j=_
  rw [show Guarded.eval xs (fresh m)=Interpreter.eval (lines rs) (fresh m) from Guarded.ordinary ..,actual.2.2.2.2.1]
  rfl

theorem line_fee (rs : List Row) (cap : ℕ) (bounded : Inside cap rs) : (lines rs).length≤rs.length*(6*cap+3) := by
  induction rs with
  | nil=>simp [lines]
  | cons r rs ih=>
    obtain ⟨x,y,w⟩:=bounded r List.mem_cons_self
    have tail:=ih (fun p h=>bounded p (List.mem_cons_of_mem _ h))
    simp only [lines,List.flatMap_cons,List.length_append,line_length,List.length_cons,Nat.succ_mul rs.length]
    unfold lines at tail
    unfold price
    omega

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.row_memory
