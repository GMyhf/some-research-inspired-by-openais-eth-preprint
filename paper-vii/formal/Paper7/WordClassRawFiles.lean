import Paper7.PhysicalReaderCombinators
import Paper7.WordSimulationCompiler

/-! A finite file grammar for the freely composable bounded-word model.
Every scalar literal, input projection, initialized address/value record and
port list is serialized. The width budget is the length of an explicit
allocation field. The reader pays all delimiter and suffix-length scans. -/

namespace Paper7.WordClass

open BitStream

structure Field (A : Type) where
  codec : Codec A
  read : Tape → WeightedRaw.Reader.Run A
  factor : ℕ
  checked : PhysicalReader.Bound codec read factor
  positive : ∀ x, 0<codec.size x

namespace Field

def bit : Field Bool := ⟨Codec.flag,WeightedRaw.Reader.bit,1,PhysicalReader.bit_bound,fun _=>by change 0<1; decide⟩

def number : Field ℕ := ⟨BitStream.header,WeightedRaw.Reader.header,4,PhysicalReader.header_bound,
  fun n=>by simp [BitStream.header]⟩

def pair (a : Field A) (b : Field B) : Field (A×B) :=
  ⟨a.codec.pair b.codec,PhysicalReader.pair a.read b.read,a.factor+b.factor+2,
    PhysicalReader.pair_bound _ _ _ _ _ _ a.checked b.checked,fun z => by
      change 0<a.codec.size z.1+b.codec.size z.2
      have h := a.positive z.1
      omega⟩

def via (a : Field A) (e : B ≃ A) : Field B :=
  ⟨a.codec.via e,PhysicalReader.via a.read e,a.factor+1,PhysicalReader.via_bound _ _ _ e a.checked,
    fun z => a.positive (e z)⟩

def list (a : Field A) : Field (List A) := by
  let C := 2*a.factor
  have within : WeightedRaw.Reader.Within a.codec a.read C := by
    intro N x tail cap
    obtain ⟨t,v,b⟩ := a.checked N x tail cap
    refine ⟨t,v,b.trans ?_⟩
    apply Nat.mul_le_mul_right
    have pos := a.positive x
    dsimp only [C]
    nlinarith [Nat.mul_le_mul_left a.factor pos]
  exact ⟨BitStream.sequence a.codec,WeightedRaw.Reader.sequence a.read,C+3,
    PhysicalReader.fromWithin _ _ _ (WeightedRaw.Reader.sequence_good _ _ _ within),
    fun xs => by cases xs <;> simp [BitStream.sequence,listSize]⟩

theorem original (g : Field A) (x : A) :
    (g.read (g.codec.bits x)).1=some (x,[]) ∧
    (g.read (g.codec.bits x)).2≤g.factor*((g.codec.bits x).length+1)^2 := by
  obtain ⟨t,v,b⟩ := g.checked (g.codec.bits x).length x [] (by rw [Codec.bit_length];simp)
  change g.read (g.codec.bits x)=(some (x,[]),t) at v
  rw [v]
  refine ⟨rfl,?_⟩
  rw [Codec.bit_length] at b ⊢
  simpa only [pow_two,Nat.mul_assoc] using b

end Field

/-- Boolean sources distinguish input-bit references from explicit constants. -/
abbrev Origin := Bool × ℕ
abbrev BankRecord := Bool × List Origin × List Origin

structure OpRow where
  opcode : ℕ
  width : ℕ
  targetWidth : ℕ
  literal : Tape
  left : List ℕ
  right : List ℕ

def opFields : OpRow ≃ ℕ×ℕ×ℕ×Tape×List ℕ×List ℕ where
  toFun a := (a.opcode,a.width,a.targetWidth,a.literal,a.left,a.right)
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2⟩
  left_inv a := by cases a;rfl
  right_inv _ := rfl

def opField : Field OpRow :=
  (Field.number.pair (Field.number.pair (Field.number.pair (Field.bit.list.pair
    (Field.number.list.pair Field.number.list))))).via opFields

structure Controller where
  body : List OpRow
  outputs : List ℕ

def controllerField : Field Controller :=
  (opField.list.pair Field.number.list).via
    ⟨fun d=>(d.body,d.outputs),fun d=>⟨d.1,d.2⟩,fun d=>by cases d;rfl,fun _=>rfl⟩

structure ProgramFile where
  allocation : Tape
  halt : ℕ
  registers : List Origin
  pc : List ℕ
  fetch : Controller
  execute : Controller
  defaultCode : List Origin
  defaultData : List Origin
  code : List BankRecord
  memory : List BankRecord
  outputs : List ℕ

def programFields : ProgramFile ≃ Tape×ℕ×List Origin×List ℕ×Controller×Controller×
    List Origin×List Origin×List BankRecord×List BankRecord×List ℕ where
  toFun x := (x.allocation,x.halt,x.registers,x.pc,x.fetch,x.execute,x.defaultCode,x.defaultData,x.code,x.memory,x.outputs)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2.1,x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.2.2⟩
  left_inv a := by cases a;rfl
  right_inv _ := rfl

def origins := (Field.bit.pair Field.number).list
def records := (Field.bit.pair (origins.pair origins)).list

def file : Field ProgramFile :=
  (Field.bit.list.pair (Field.number.pair (origins.pair (Field.number.list.pair
    (controllerField.pair (controllerField.pair (origins.pair (origins.pair
      (records.pair (records.pair Field.number.list)))))))))).via programFields

theorem reads_original (p : ProgramFile) :
    (file.read (file.codec.bits p)).1=some (p,[]) ∧
    (file.read (file.codec.bits p)).2 ≤ file.factor*((file.codec.bits p).length+1)^2 := file.original p

end Paper7.WordClass
#print axioms Paper7.WordClass.reads_original
