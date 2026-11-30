import Paper7.WordClassTraceCircuit
import Paper7.WordMultiTapeFlatExecution

set_option maxRecDepth 16000

namespace Paper7.WordClass

open WordSimulation BitStream WordSimulation.MultiTape

def bytes (d : ProgramFile) := (file.codec.bits d).length

theorem file_size (d : ProgramFile) :
    bytes d=Field.bit.list.codec.size d.allocation+Field.number.codec.size d.halt+
      origins.codec.size d.registers+Field.number.list.codec.size d.pc+
      controllerField.codec.size d.fetch+controllerField.codec.size d.execute+
      origins.codec.size d.defaultCode+origins.codec.size d.defaultData+
      records.codec.size d.code+records.codec.size d.memory+Field.number.list.codec.size d.outputs := by
  rw [bytes,Codec.bit_length]
  change _+(_+(_+(_+(_+(_+(_+(_+(_+(_+_)))))))))=_
  dsimp only [programFields,Equiv.coe_fn_mk]
  omega

theorem list_fit (f : Field A) (xs : List A) : xs.length < f.list.codec.size xs :=
  list_height f.codec xs

theorem controller_fit (d : Controller) : d.body.length+d.outputs.length+1≤controllerField.codec.size d := by
  have L := list_fit opField d.body
  have R := list_fit Field.number d.outputs
  change _≤opField.list.codec.size d.body+Field.number.list.codec.size d.outputs
  omega

theorem dimensions (d : ProgramFile) :
    width d+registers d+d.fetch.body.length+d.execute.body.length+
    d.code.length+d.memory.length+d.outputs.length≤bytes d := by
  have A:=list_fit Field.bit d.allocation
  have R:=list_fit (Field.bit.pair Field.number) d.registers
  have F:=controller_fit d.fetch
  have E:=controller_fit d.execute
  have C:=list_fit (Field.bit.pair (origins.pair origins)) d.code
  have M:=list_fit (Field.bit.pair (origins.pair origins)) d.memory
  have O:=list_fit Field.number d.outputs
  rw [file_size]
  dsimp only [width,registers,origins,records] at *
  omega

/-- The optional two shared initializer gates are charged also at zero steps. -/
theorem original_gate_bound (d : ProgramFile) (n T : ℕ) :
    (compiled d n T).gates≤2+8*T*(bytes d+n+T+1)*Native.limit (width d) := by
  apply (bit_gates d n T).trans
  have cap:=dimensions d
  let p:=width d
  let L:=Native.limit p
  have one : 1≤L := (by nlinarith : 1≤120*(p+1)^2).trans (Native.square_le_limit p)
  have search : 5*p+2≤L := (by nlinarith : 5*p+2≤120*(p+1)^2).trans (Native.square_le_limit p)
  have count : d.code.length+d.memory.length+T≤bytes d+n+T+1 := by omega
  have rows : d.fetch.body.length+d.execute.body.length≤bytes d+n+T+1 := by omega
  have regs : registers d≤bytes d+n+T+1 := by omega
  have work := Nat.mul_le_mul count search
  have inst := Nat.mul_le_mul_right L rows
  have mass : bytes d+n+T+1≤(bytes d+n+T+1)*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left _ one
  have factor : (d.code.length+d.memory.length+T)*(5*p+2)+(2+(d.fetch.body.length+d.execute.body.length)*L)+
      3*registers d+1≤8*((bytes d+n+T+1)*L) := by omega
  calc
    _≤2+T*(8*((bytes d+n+T+1)*L)) := Nat.add_le_add_left (Nat.mul_le_mul_left T factor) _
    _=_ := by dsimp only [L,p]; ring

def machineFile (d : ProgramFile) (n T : ℕ) :=
  Flat.bytecode (compiled d n T) (fun j=>(⟨j.val,false⟩ : Flat.Sig)) n id

theorem physical_execution (d : ProgramFile) (x : Fin n→Bool) (T : ℕ) :
    let code:=machineFile d n T
    let actual:=run Interpreter.machine (Interpreter.embed (Interpreter.programTape code)
      (Interpreter.fresh (Flat.external x))) code.length
    (∀i : Fin d.outputs.length,actual.tape 2 i.val 0=result d x T i) ∧
    code.length≤((compiled d n T).gates+d.outputs.length)*(6*(n+(compiled d n T).gates+d.outputs.length)+3)+
      d.outputs.length*(2*(n+(compiled d n T).gates+d.outputs.length)+1) := by
  simp only [machineFile,←bit_output]
  exact Flat.finite_program (compiled d n T) x

end Paper7.WordClass
#print axioms Paper7.WordClass.original_gate_bound
#print axioms Paper7.WordClass.physical_execution
