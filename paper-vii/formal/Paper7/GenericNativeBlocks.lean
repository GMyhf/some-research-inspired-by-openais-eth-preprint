import Paper7.GenericNativeGiven

/-! The printed target is itself a native DAG, made of the explicitly
listed primitive sub-DAGs and structural output aliases. Its semantics
runs those primitive sub-DAGs. Flattening constructs an ordinary shared
primitive DAG and preserves every register and every applicability check. -/
namespace Paper7.GenericNative.Blocks
open SharedCircuit NativeDfsControl NativeDfsControl.Files
open FileRefs FileNodes FileCompiler NormalBarrier.QuotientRecovery

def refName {w n : ℕ} : Port (Fin w) n → Word
  | .input i=>Given.inputName i.val
  | .gate i=>Given.gateName (n-1-i.val)

structure Block (S : Signature) (w n : ℕ) where
  Inputs : Type
  native : Macro S Inputs
  args : Inputs → Port (Fin w) n
  slot : Inputs → Fin 2
  labels : Fin 2 → Word
  connected : ∀j,labels (slot j)=refName (args j)

def Block.value {S : Signature} {w n : ℕ} (x : Fin w → S.Value)
    (b : Block S w n) (old : Fin n → S.Value) :=
  b.native.value (fun j=>(b.args j).value x old)
def Block.allowed {S : Signature} {w n : ℕ} (x : Fin w → S.Value)
    (b : Block S w n) (old : Fin n → S.Value) :=
  Legal (fun j=>(b.args j).value x old) b.native.body

def Block.task {S : Signature} {w n : ℕ} (opcode : S.Op → Word) (b : Block S w n) : MacroFile :=
  let m:=Syntax.template opcode (b.native.rename b.slot)
  ⟨⟨Given.gateName n,[b.labels 0,b.labels 1]⟩,m.body,m.result,
    by intro r hr a ha k hk;exact m.valid r hr a ha k hk,
    by intro k hk;exact m.result_valid k hk⟩

def Block.file {S : Signature} {w n : ℕ} (opcode : S.Op → Word) (b : Block S w n) :=
  pair (Given.gateName n) (b.task opcode).output

def files {S : Signature} {w : ℕ} (opcode : S.Op → Word) :
    {n : ℕ} → Program (Block S w) n → List Word
  | _,.empty=>[]
  | _,.push p b=>files opcode p++[b.file opcode]

def fromGate {S : Signature} (T : Truth S) {w n : ℕ} : BoolGate (Fin w) n → Block S w n
  | .input i=>⟨Unit,⟨0,.empty,.input ()⟩,fun _=>.input i,fun _=>0,
    fun _=>Given.inputName i.val,fun _=>rfl⟩
  | .constant b=>⟨Empty,T.constant b,Empty.elim,Empty.elim,fun _=>[],fun e=>e.elim⟩
  | .nand i j=>⟨Bool,T.nand,fun b=>.gate (if b then j else i),fun b=>if b then 1 else 0,
    fun k=>if k.val=0 then Given.gateName (n-1-i.val) else Given.gateName (n-1-j.val),
    by intro b;cases b <;>rfl⟩

def translate {S : Signature} (T : Truth S) {w : ℕ} :
    {n : ℕ} → Program (BoolGate (Fin w)) n → Program (Block S w) n
  | _,.empty=>.empty
  | _,.push p g=>(translate T p).push (fromGate T g)

theorem gate_value {S : Signature} (T : Truth S) {w n : ℕ}
    (g : BoolGate (Fin w) n) (x : Fin w → Bool) (old : Fin n → Bool) :
    (fromGate T g).value (T.bit ∘ x) (T.bit ∘ old)=T.bit (g.interpret x old) := by
  cases g with
  | input i=>rfl
  | constant b=>
    change (T.constant b).value _=T.bit b
    convert T.constant_value b using 1
    congr 1
    funext e;exact e.elim
  | nand i j=>
    have e : (fun b : Bool=>(T.bit ∘ old) (if b then j else i))=
        fun b : Bool=>T.bit (if b then old j else old i) := by funext b;cases b <;>rfl
    change T.nand.value (fun b=>(T.bit ∘ old) (if b then j else i))=_
    rw [e,T.nand_value];rfl

theorem values {S : Signature} (T : Truth S) {w n : ℕ}
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) :
    (translate T p).run (Block.value (T.bit ∘ x))=T.bit ∘ p.run (BoolGate.interpret x) := by
  induction p with
  | empty=>exact funext (fun i=>i.elim0)
  | push p g ih=>
    funext i
    refine Fin.cases ?_ (fun j=>congrFun ih j) i
    change (fromGate T g).value (T.bit ∘ x) ((translate T p).run (Block.value (T.bit ∘ x)))=_
    rw [ih,gate_value];rfl

def reference {S : Signature} {I : Type} {n : ℕ} (s : State S I (Fin n)) :
    Port I n → Port I s.size
  | .input i=>.input i
  | .gate i=>s.names i

theorem reference_value {S : Signature} {I : Type} {n : ℕ} (s : State S I (Fin n))
    (x : I → S.Value) (r : Port I n) :
    (reference s r).value x (s.body.run (Gate.value x))=r.value x (s.values x) := by
  cases r <;>rfl

def flatten {S : Signature} {w : ℕ} : {n : ℕ} → Program (Block S w) n → State S (Fin w) (Fin n)
  | _,.empty=>⟨0,.empty,Fin.elim0⟩
  | _,.push p b=>(flatten p).call b.native (fun j=>reference (flatten p) (b.args j))

theorem flatten_values {S : Signature} {w n : ℕ} (p : Program (Block S w) n) (x : Fin w → S.Value) :
    (flatten p).values x=p.run (Block.value x) := by
  induction p with
  | empty=>exact funext (fun i=>i.elim0)
  | push p b ih=>
    change ((flatten p).call b.native _).values x=_
    rw [State.call_values]
    simp_rw [reference_value,ih]
    rfl

def Valid {S : Signature} {w : ℕ} (x : Fin w → S.Value) :
    {n : ℕ} → Program (Block S w) n → Prop
  | _,.empty=>True
  | _,.push p b=>Valid x p ∧ b.allowed x (p.run (Block.value x))

theorem flatten_legal {S : Signature} {w n : ℕ} (p : Program (Block S w) n)
    (x : Fin w → S.Value) (valid : Valid x p) : Legal x (flatten p).body := by
  induction p with
  | empty=>trivial
  | push p b ih=>
    apply State.call_legal _ _ _ _ (ih valid.1)
    simp_rw [reference_value,flatten_values]
    exact valid.2

theorem gate_legal {S : Signature} (T : Truth S) {w n : ℕ}
    (g : BoolGate (Fin w) n) (x : Fin w → Bool) (old : Fin n → Bool) :
    (fromGate T g).allowed (T.bit ∘ x) (T.bit ∘ old) := by
  cases g with
  | input i=>trivial
  | constant b=>
    change Legal _ (T.constant b).body
    convert T.constant_legal b using 1
    funext e;exact e.elim
  | nand i j=>
    have e : (fun b : Bool=>(T.bit ∘ old) (if b then j else i))=
        fun b : Bool=>T.bit (if b then old j else old i) := by funext b;cases b <;>rfl
    change Legal (fun b=>(T.bit ∘ old) (if b then j else i)) T.nand.body
    rw [e];exact T.nand_legal _ _

theorem translated_legal {S : Signature} (T : Truth S) {w n : ℕ}
    (p : Program (BoolGate (Fin w)) n) (x : Fin w → Bool) : Valid (T.bit ∘ x) (translate T p) := by
  induction p with
  | empty=>trivial
  | push p g ih=>
    refine ⟨ih,?_⟩
    change (fromGate T g).allowed (T.bit ∘ x) ((translate T p).run (Block.value (T.bit ∘ x)))
    rw [values];exact gate_legal T g x _

theorem flattened_size {S : Signature} (T : Truth S) {w n : ℕ}
    (p : Program (BoolGate (Fin w)) n) : (flatten (translate T p)).size≤n*T.limit := by
  induction p with
  | empty=>exact Nat.zero_le _
  | push p g ih=>
    change ((flatten (translate T p)).call (fromGate T g).native _).size≤_
    rw [State.call_size]
    have small : (fromGate T g).native.size≤T.limit := by
      cases g with
      | input i=>exact Nat.zero_le _
      | constant b=>exact T.constant_size b
      | nand i j=>exact Nat.le_max_right _ _
    simpa [Nat.add_mul] using Nat.add_le_add ih small

theorem gate_file {S : Signature} (opcode : S.Op → Word) (T : Truth S) {w n : ℕ}
    (g : BoolGate (Fin w) n) :
    (fromGate T g).file opcode=(FileCompiler.Task.mk (Syntax.library opcode T) (Given.site g)).output := by
  cases g with
  | input i=>rfl
  | constant b=>cases b <;>rfl
  | nand i j=>rfl

theorem translated_files {S : Signature} (opcode : S.Op → Word) (T : Truth S) {w n : ℕ}
    (p : Program (BoolGate (Fin w)) n) :
    files opcode (translate T p)=(Given.sites p).map
      (fun s=>(FileCompiler.Task.mk (Syntax.library opcode T) s).output) := by
  induction p with
  | empty=>rfl
  | push p g ih=>simp only [translate,files,Given.sites,List.map_append,List.map_singleton,ih,gate_file]

theorem same_file {S : Signature} (opcode : S.Op → Word) (T : Truth S) (c : Given.Circuit) :
    FoldFiles.frames (files opcode (translate T c.body))=Given.target opcode T c := by
  rw [translated_files]
  unfold Given.target ProgramFile.output Given.task ProgramFile.task
  apply congrArg FoldFiles.frames
  apply List.ext_getElem
  · simp
  · intro i hi hj;simp

theorem printed {S : Signature} (opcode : S.Op → Word) (T : Truth S) :
    Prints Given.source (fun c=>FoldFiles.frames (files opcode (translate T c.body))) :=
  (Given.generated opcode T).congr (fun c=>(same_file opcode T c).symm)

theorem original {S : Signature} (opcode : S.Op → Word) (T : Truth S) :
    Prints Given.source (fun c=>FoldFiles.frames (files opcode (translate T c.body))) ∧
    ∀c : Given.Circuit,(flatten (translate T c.body)).size≤c.size*T.limit ∧
      ∀x,Legal (T.bit ∘ x) (flatten (translate T c.body)).body ∧
        (flatten (translate T c.body)).values (T.bit ∘ x)=T.bit ∘ c.body.run (BoolGate.interpret x) := by
  refine ⟨printed opcode T,fun c=>⟨flattened_size T c.body,fun x=>⟨?_,?_⟩⟩⟩
  · exact flatten_legal _ _ (translated_legal T c.body x)
  · exact (flatten_values _ _).trans (values T c.body x)

#print axioms flatten_values
#print axioms flatten_legal
#print axioms flattened_size
#print axioms translated_files
#print axioms original
end Paper7.GenericNative.Blocks
