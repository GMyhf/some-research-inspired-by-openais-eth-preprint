import Paper7.NormalBarrierOwnedEntryFile
import Paper7.NativeValueCNFHeader

/-! The original graph entry request addresses an actual stored Boolean
program. A bounded binary address scan selects that record, and the
supplied port bits are copied in their declared order before private
assignments are enumerated. No pre-evaluated entry table is stored. -/
noncomputable section
namespace Paper7.NormalBarrier.EntryDirectory
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open QuotientRecovery WordClass.Physical CircuitLanguages CircuitLanguages.Preparation CircuitEncoding
attribute [local irreducible] Prints Computes

structure Template where
  ports : ℕ
  hidden : ℕ
  factors : ℕ
  atoms : Fin factors→OwnedEntryFile.Atom (ports+hidden)
def Template.rows (p : Template) := List.ofFn (fun j=>(p.atoms j).file)
def Template.file (p : Template) : Word :=
  pair (tally p.ports) (pair (tally p.hidden) (pair (tally p.factors) (FoldFiles.frames p.rows)))
structure Directory where
  context_ : Word
  N : ℕ
  programs : Fin N→Template
def Directory.rows (a : Directory) := List.ofFn (fun j=>(a.programs j).file)
def Directory.source (a : Directory) : Word := pair a.context_ (FoldFiles.frames a.rows)
structure Query where
  directory : Directory
  index : Fin directory.N
  width : ℕ
  fits : index.val<2^width
  bits : Word
def Query.source (a : Query) : Word :=
  pair a.directory.source (pair (Code.field a.width a.index.val) a.bits)
def Query.template (a : Query) := a.directory.programs a.index
def Query.input (a : Query) : Fin a.template.ports→Bool := fun j=>a.bits[j.val]?.getD false
def Query.program (a : Query) : OwnedEntryFile.Program :=
  ⟨a.template.ports,a.template.hidden,a.template.factors,a.template.atoms,a.input⟩

theorem index : Num Query.source (fun a=>a.index.val) := by
  let s:=Query.source
  have bank:Prints s (fun a=>FoldFiles.frames a.directory.rows):=(copy s).first.second
  have count_:Num s (fun a=>a.directory.N):=
    (frame_count bank).congr (fun a=>by simp [Directory.rows])
  have bits:Prints s (fun a=>Code.field a.width a.index.val):=(copy s).second.first
  have bounded (a : Query) : BinaryIndex.value (Code.field a.width a.index.val)≤a.directory.N := by
    rw [BinaryIndex.field_val _ _ a.fits];exact a.index.isLt.le
  exact (CNFPad.bounded_number s _ _ bits count_ bounded).congr
    (fun a=>congrArg tally (BinaryIndex.field_val _ _ a.fits))

theorem selected : Prints Query.source (fun a=>a.template.file) := by
  let s:=Query.source
  let k (a : Query) : Fin a.directory.rows.length:=⟨a.index.val,by simp [Directory.rows]⟩
  have pos:Num s (fun a=>(k a).val):=index
  apply (item (copy s).first.second k pos).congr
  intro a;simp [Directory.rows,k,Query.template]

theorem ports : Num Query.source (fun a=>a.template.ports):=selected.first
theorem hidden : Num Query.source (fun a=>a.template.hidden):=selected.second.first
theorem factors : Num Query.source (fun a=>a.template.factors):=selected.second.second.first
theorem context_ : Prints Query.source (fun a=>a.directory.context_):=(copy Query.source).first.first

theorem inputs : Prints Query.source (fun a=>List.ofFn a.input) := by
  let s:=indexed Query.source (fun a=>a.template.ports)
  have raw:Prints s (fun z=>z.1.bits):=(copy s).first.second.second
  have i:Num s (fun z=>z.2.val):=(copy s).second
  exact vector Query.source (fun a=>a.template.ports) Query.input ports (at_bit raw i)

theorem program_data : Prints Query.source (fun a=>a.program.data) :=
  inputs.both selected.second.second.second

end Paper7.NormalBarrier.EntryDirectory
#print axioms Paper7.NormalBarrier.EntryDirectory.index
#print axioms Paper7.NormalBarrier.EntryDirectory.program_data
