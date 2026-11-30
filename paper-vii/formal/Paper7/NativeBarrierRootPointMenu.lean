import Paper7.NativeBarrierRootPointFile
import Paper7.NativeDfsGeneralKeep
import Paper7.NativeDfsPolynomialChoice
import Paper7.NativeDfsPolynomialBatch

/-! The original root file is scanned at all grid ordinals. The real
residue test selects exactly the retained points; a discarded point
returns no row records and does not call the point-recovery machine. -/
noncomputable section
namespace Paper7.NativeBarrierRecovery
open NativeDfsControl NativeDfsControl.Files NativeDfsOrigin.Table
open NativeBarrier NativeMesh NativeBudget NativeDfsSchedule.Point.Menu
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

attribute [local irreducible] Root.M Root.C NativeDfsLagrange.Original.n0

structure Problem where
  root:Root
  room:root.N≤2^(PermissionModulusSchedule.degree root.s)
  small:root.u≤root.k+1

def Problem.source (r:Problem):List Bool:=r.root.source
def Problem.slots (r:Problem):ℕ:=2^((r.root.k+1)+1)
abbrev Query:=Σr:Problem,Fin r.slots

def Query.source (q:Query):List Bool:=pair q.1.source (tally q.2.val)
def Query.mark (q:Query):Bool:=keep (q.1.root.k+1) q.1.root.u q.2

def Query.point (q:Query) (h:q.mark=true):Point where
  root:=q.1.root
  t:=⟨slot q.2,(retained q.2).mp ((NativePhysicalSlots.member ..).mpr h)⟩
  room:=q.1.room

def Query.entries (q:Query):List (Entry q.1.root.parent):=
  if h:q.mark=true then (q.point h).entries else []
def Query.reply (q:Query):List Bool:=recordFile q.entries

theorem Query.parent_file:Prints Query.source (fun q=>q.1.root.parent.source):=
  (fst_ (fun q:Query=>q.1.source) (fun q=>tally q.2.val)).then_
    (fst_ (fun q:Query=>q.1.root.parent.source)
      (fun q=>pair (tuple q.1.root.params) (NativeBarrierSource.switches q.1.root.switch)))

theorem Query.parent_field (j:Fin 7):Prints Query.source (fun q=>tally (q.1.root.parent.params j)):=
  Query.parent_file.then_ (rawTerm (by decide:7≤252) (fun q:Query=>q.1.root.parent.params) (fun _=>[]) (.var j))

theorem Query.flag:Prints Query.source (fun q=>[q.mark]):=by
  let ns:=fun q:Query=>NativeGeneralKeep.dims (q.1.root.k+1) q.1.root.u q.2.val
  have fields (j:Fin 3):Prints Query.source (fun q=>tally (ns q j)):=by
    fin_cases j
    · exact Query.parent_field 1
    · exact Query.parent_field 3
    · exact snd_ (fun q:Query=>q.1.source) (fun q=>tally q.2.val)
  have request:=frame Query.source (by decide:3≤252) ns (fun _=>[]) fields (constant _ [])
  obtain ⟨D,o,F,A,e,clock,run_⟩:=NativeGeneralKeep.ordinary
  exact Prints.raw (q:=fun q:Query=>RawFamily.binarySource (by decide:3≤252) (ns q) [])
    (b:=fun q=>[q.mark]) request clock
    (fun q=>run_ (q.1.root.k+1) q.1.root.u q.2.val q.1.small)

abbrev Good:={q:Query//q.mark=true}
abbrev Discard:={q:Query//q.mark=false}

theorem Query.discarded:Computes (Query.source∘@Subtype.val Query (fun q=>q.mark=false))
    (Query.reply∘@Subtype.val Query (fun q=>q.mark=false)):=by
  apply (constant (Query.source∘@Subtype.val Query (fun q=>q.mark=false)) []).computes.congr
  intro q
  change []=recordFile (Query.entries q.val)
  rw [Query.entries,dif_neg (by rw [q.property];decide)]
  rfl

theorem Query.retained_file:Computes (Query.source∘@Subtype.val Query (fun q=>q.mark=true))
    (Query.reply∘@Subtype.val Query (fun q=>q.mark=true)):=by
  have file:=Point.original_records.reindex (fun q:Good=>q.val.point q.property)
  have same (q:Good):Point.source (q.val.point q.property)=q.val.source:=by
    unfold Point.source Query.source Query.point
    rw [val_slot]
    rfl
  have actual:=file.source_congr same
  apply actual.congr
  intro q
  simp only [Function.comp_def,Query.reply,Query.entries,dif_pos q.property]

theorem Query.ordinary:Computes Query.source Query.reply:=by
  apply Computes.partition Query.source Query.reply Query.mark Query.flag
    (@Subtype.val Query (fun q=>q.mark=false)) (@Subtype.val Query (fun q=>q.mark=true))
    Query.discarded Query.retained_file
  intro q
  cases h:q.mark
  · exact Or.inl ⟨⟨q,h⟩,rfl,rfl⟩
  · exact Or.inr ⟨⟨q,h⟩,rfl,rfl⟩

end Paper7.NativeBarrierRecovery
#print axioms Paper7.NativeBarrierRecovery.Query.ordinary
