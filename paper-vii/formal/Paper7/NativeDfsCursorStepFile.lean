import Paper7.NativeDfsCursorSnapshot
import Paper7.NativeDfsRawParameterFields
import Paper7.AlgebraPermissionExposedSliceFile
/-! A fixed, callable single transition of the original address DFS,
with the complete next live bank, stop/yield bits and address rows.
An enclosing contraction can save the bank while its child executes. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime.Cursor
open Bank Hardware NativeDfsControl NativeDfsControl.Files NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Visit where
  frame:Frame
  i:ℕ

def Visit.raw (a:Visit):Input:=RawFamily.binarySource (by decide:5≤252) a.frame.values (a.frame.saved a.i)
def Visit.source (a:Visit):List Bool:=Fields.bits a.raw
def Visit.bank (a:Visit):List Bool:=a.frame.saved (a.i+1)
def Visit.halt (a:Visit):Bool:=a.frame.after a.i 0
def Visit.yielded (a:Visit):Bool:=a.frame.after a.i (a.frame.issue:ℕ)
def Visit.words (a:Visit):List Bool:=a.frame.bytes a.i

def Visit.resume (a:Visit):Input:=RawFamily.binarySource (by decide:5≤252) a.frame.values a.bank
def Visit.out (a:Visit):List Bool:=a.halt::a.yielded::pair (Fields.bits a.resume) a.words

theorem window (p n:Term 5):Prints Visit.source (fun a=>view (a.frame.after a.i) (p.eval a.frame.values) (n.eval a.frame.values)):=by
  obtain ⟨D,o,F,A,e,clk,out⟩:=PermissionExposedSliceFile.ordinary program (by decide:5≤252) p n
  exact (copy Visit.source).raw clk (fun a=>out a.frame.values (a.frame.saved a.i))

theorem single (p:Term 5):Prints Visit.source (fun a=>[a.frame.after a.i (p.eval a.frame.values:ℕ)]):=by
  apply (window p (.constant 1)).congr;intro a
  change view _ _ 1=[_];rw [view_ofFn,List.ofFn_succ];rfl

theorem bank:Prints Visit.source Visit.bank:=(window (.constant 0) baseT).congr (fun a=>resumed a.frame a.i)

theorem address_file:Prints Visit.source Visit.words:=by
  obtain ⟨D,o,F,A,e,clk,pr⟩:=Stream.physical (by decide:5≤252) (.seq program grid) script boundT endT
  apply (copy Visit.source).raw clk;intro a
  have h:=pr a.frame.values (a.frame.saved a.i) (limit_pos a.frame)
  simpa only [Family.rows,rows_append] using h

attribute [local irreducible] Frame.values Frame.saved Frame.after Frame.bytes

theorem ordinary:Prints Visit.source Visit.out:=by
  let hk:5≤252:=by decide
  have fields (j:Fin 5):Prints Visit.source (fun a=>tally (a.frame.values j)):=
    raw_field (fun a:Visit=>a.frame.values) (fun a:Visit=>a.frame.saved a.i) hk j
  have next_:Prints Visit.source (fun a=>Fields.bits a.resume):=Files.frame Visit.source hk (fun a=>a.frame.values) Visit.bank fields bank
  have halt:Prints Visit.source (fun a=>[a.halt]):=single (.constant 0)
  have yield_:Prints Visit.source (fun a=>[a.yielded]):=single (Micro.one D)
  exact halt.append (yield_.append (next_.both address_file))
end Paper7.NativeDfsBudget.Masked.Runtime.Cursor
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.Cursor.ordinary
