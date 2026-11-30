import Paper7.GenericNativeFileCompiler
import Paper7.GenericNativeAtomic

/-! Canonical primitive-gate serialization. Internal wire names are
their creation indices. These names are public and strictly precede
their uses. No native operation, intermediate value or source wire is
lost when the actual macro file is handed to the physical compiler. -/
namespace Paper7.GenericNative.Syntax
open SharedCircuit NativeDfsControl NativeDfsControl.Files
open FileRefs FileNodes FileCompiler

def port {n : ℕ} : Port (Fin 2) n → FileRefs.Ref
  | .input i => .input i.val
  | .gate i => .local_ (tally (n-1-i.val))

theorem port_input {n : ℕ} (r : Port (Fin 2) n) (k : ℕ) (h : port r=.input k) : k<2 := by
  cases r with
  | input i => cases h;exact i.isLt
  | gate i => cases h

def row {S : Signature} (opcode : S.Op → Word) {n : ℕ} (g : Gate S (Fin 2) n) : Node :=
  ⟨tally n,opcode g.op,List.ofFn (fun j=>port (g.args j))⟩

def rows {S : Signature} (opcode : S.Op → Word) :
    {n : ℕ} → Program (Gate S (Fin 2)) n → List Node
  | _,.empty=>[]
  | _,.push p g=>rows opcode p++[row opcode g]

theorem row_valid {S : Signature} (opcode : S.Op → Word) {n : ℕ} (g : Gate S (Fin 2) n)
    (r : FileRefs.Ref) (inside : r∈(row opcode g).refs) (k : ℕ) (h : r=.input k) : k<2 := by
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp inside
  exact port_input _ k h

theorem rows_valid {S : Signature} (opcode : S.Op → Word) {n : ℕ} (p : Program (Gate S (Fin 2)) n) :
    ∀r∈rows opcode p,∀a∈r.refs,∀k,a=.input k→k<2 := by
  induction p with
  | empty=>simp [rows]
  | push p g ih=>
    intro r hr a ha k hk
    rcases List.mem_append.mp hr with old|new
    · exact ih r old a ha k hk
    · have eq : r=row opcode g:=by simpa using new
      subst r;exact row_valid opcode g a ha k hk

def template {S : Signature} (opcode : S.Op → Word) (m : Macro S (Fin 2)) : Template :=
  ⟨rows opcode m.body,port m.result,rows_valid opcode m.body,port_input m.result⟩

theorem rows_count {S : Signature} (opcode : S.Op → Word) {n : ℕ} (p : Program (Gate S (Fin 2)) n) :
    (rows opcode p).length=n := by
  induction p with
  | empty=>rfl
  | push p g ih=>simp [rows,ih]

theorem name_exact {S : Signature} (opcode : S.Op → Word) {n : ℕ} (g : Gate S (Fin 2) n) :
    (row opcode g).name=tally n ∧ (row opcode g).opcode=opcode g.op ∧
      (row opcode g).refs.length=S.arity g.op := by simp [row]

theorem earlier {n : ℕ} (i : Fin n) : n-1-i.val<n := by omega

/-- The serialization contains the actual argument list, in order. -/
theorem actual_argument {S : Signature} (opcode : S.Op → Word) {n : ℕ}
    (g : Gate S (Fin 2) n) (j : Fin (S.arity g.op)) :
    (row opcode g).refs[j.val]'(by simp [row])=port (g.args j) := by simp [row]

def argument {S : Signature} {n : ℕ} (x : Fin 2 → S.Value) (old : Fin n → S.Value)
    (r : FileRefs.Ref) : S.Value := match r with
  | .input k=>x ⟨k%2,Nat.mod_lt k (by decide)⟩
  | .local_ key=>if h : n-1-key.length<n then old ⟨n-1-key.length,h⟩ else x 0

theorem port_value {S : Signature} {n : ℕ} (x : Fin 2 → S.Value) (old : Fin n → S.Value)
    (r : Port (Fin 2) n) : argument x old (port r)=r.value x old := by
  cases r with
  | input i=>
    simp only [argument,port,Port.value,Nat.mod_eq_of_lt i.isLt]
  | gate i=>
    have rev : n-1-(n-1-i.val)=i.val:=by omega
    simp only [argument,port,tally,List.length_replicate,rev,dif_pos i.isLt,Port.value]

theorem operation_exact {S : Signature} (opcode : S.Op → Word) {n : ℕ}
    (g : Gate S (Fin 2) n) (x : Fin 2 → S.Value) (old : Fin n → S.Value) :
    S.eval g.op (fun j=>argument x old ((row opcode g).refs[j.val]'(by simp [row])))=
      g.value x old := by
  simp only [actual_argument,port_value,Gate.value]

theorem legality_exact {S : Signature} (opcode : S.Op → Word) {n : ℕ}
    (g : Gate S (Fin 2) n) (x : Fin 2 → S.Value) (old : Fin n → S.Value) :
    S.legal g.op (fun j=>argument x old ((row opcode g).refs[j.val]'(by simp [row]))) ↔
      g.allowed x old := by
  simp only [actual_argument,port_value,Gate.allowed]

def wire (S : Signature) : Macro S (Fin 2) := ⟨0,.empty,.input 0⟩
def libraryMacro {S : Signature} (T : Truth S) : Bool → Bool → Macro S (Fin 2)
  | false,false=>wire S
  | false,true=>(T.constant false).rename Empty.elim
  | true,false=>(T.constant true).rename Empty.elim
  | true,true=>T.nand.rename (fun b=>if b then 1 else 0)

def library {S : Signature} (opcode : S.Op → Word) (T : Truth S) : FileCompiler.Library :=
  ⟨fun a b=>template opcode (libraryMacro T a b)⟩

theorem library_count {S : Signature} (opcode : S.Op → Word) (T : Truth S) (a b : Bool) :
    ((library opcode T).entry a b).body.length=(libraryMacro T a b).size := rows_count ..

theorem library_value {S : Signature} (T : Truth S) (a b x y : Bool) :
    (libraryMacro T a b).value (fun j=>T.bit (if j.val=0 then x else y))=
      T.bit (if a then if b then !(x && y) else true else if b then false else x) := by
  cases a <;> cases b
  · rfl
  · rw [libraryMacro,Macro.renamed_value]
    have e : (fun j : Fin 2=>T.bit (if j.val=0 then x else y)) ∘ Empty.elim=Empty.elim :=
      funext (fun q=>q.elim)
    rw [e,T.constant_value];rfl
  · rw [libraryMacro,Macro.renamed_value]
    have e : (fun j : Fin 2=>T.bit (if j.val=0 then x else y)) ∘ Empty.elim=Empty.elim :=
      funext (fun q=>q.elim)
    rw [e,T.constant_value];rfl
  · rw [libraryMacro,Macro.renamed_value]
    have e : (fun j : Fin 2=>T.bit (if j.val=0 then x else y)) ∘ (fun b : Bool=>if b then 1 else 0)=
        fun b : Bool=>T.bit (if b then y else x) := by funext b;cases b <;>rfl
    rw [e,T.nand_value];rfl

#print axioms operation_exact
#print axioms legality_exact
#print axioms library_value
end Paper7.GenericNative.Syntax
