import Paper7.WordMultiTapePrinted

/-! A source access consists of an address and a five-bit operation.  A
unary address occurs once in this public file. The target machine's
out-and-back instructions are generated from that single occurrence. -/
namespace Paper7.WordSimulation.MultiTape.RecordSource
open Interpreter Guarded

structure Fetch where
  addr : ℕ
  instr : Cmd

def instructions (x : Fetch) := visit x.addr x.instr

def gate (r : Row) : List Fetch :=
  [⟨r.first,.plain .loadA⟩,⟨r.second,.plain .loadB⟩,⟨r.dst,.plain (.write r.lut)⟩]

def output (p : ℕ×ℕ) : List Fetch := [⟨p.1,.plain .loadA⟩,⟨p.2,.emitIf⟩]

def records (rs : List Row) (ps : List (ℕ×ℕ)) := rs.flatMap gate++ps.flatMap output

theorem plain_visit (j : ℕ) (op : Op) : visit j (.plain op)=(access j op).map Cmd.plain := by simp [visit,access]

theorem gate_code (r : Row) : (gate r).flatMap instructions=(line r).map Cmd.plain := by
  simp [gate,instructions,plain_visit,line,List.append_assoc]

theorem output_code (p : ℕ×ℕ) : (output p).flatMap instructions=loadAndEmit p := by
  simp [output,instructions,plain_visit,loadAndEmit]

theorem expands (rs : List Row) (ps : List (ℕ×ℕ)) :
    (records rs ps).flatMap instructions=Guarded.program rs ps := by
  have a : (rs.flatMap gate).flatMap instructions=(lines rs).map Cmd.plain := by
    induction rs with
    | nil=>rfl
    | cons r rs ih=>
      simpa only [List.flatMap_cons,List.flatMap_append,gate_code,lines,List.map_append] using
        congrArg (fun xs=>(line r).map Cmd.plain++xs) ih
  have b : (ps.flatMap output).flatMap instructions=driver ps := by
    induction ps with
    | nil=>rfl
    | cons p ps ih=>
      simpa only [List.flatMap_cons,List.flatMap_append,output_code,driver] using
        congrArg (fun xs=>loadAndEmit p++xs) ih
  rw [records,List.flatMap_append,a,b]
  rfl

inductive Sym where
  | begin | tick | call (c : Cmd)
  deriving DecidableEq

def record (x : Fetch) := Sym.begin::(List.replicate x.addr .tick++[.call x.instr])
def file (xs : List Fetch) := xs.flatMap record

theorem record_len (x : Fetch) : (record x).length=x.addr+2 := by simp [record]

def ticks (x : Fetch) := 3*x.addr+4

theorem size_cost (xs : List Fetch) :
    ((xs.map ticks).sum≤3*(file xs).length) ∧ (xs.flatMap instructions).length≤2*(file xs).length := by
  induction xs with
  | nil=>simp [file]
  | cons x xs ih=>
    change _ ∧ (instructions x++xs.flatMap instructions).length≤2*(record x++file xs).length
    simp only [file,List.flatMap_cons,List.length_append,record_len,List.map_cons,List.sum_cons,instructions,visit_length,ticks] at *
    omega

end Paper7.WordSimulation.MultiTape.RecordSource
#print axioms Paper7.WordSimulation.MultiTape.RecordSource.expands
