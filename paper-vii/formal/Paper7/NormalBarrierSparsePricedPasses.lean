import Paper7.NormalBarrierSparseSecondPass

/-! The actual two-phase file algorithms with an arbitrary common
entry-time factor. All candidate and pin calls are genuine machines,
and the zero-width second phase performs no local query. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open NativeDfsActive CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuotientRecovery OwnedTemplateFiles
attribute [local irreducible] Prints Computes

theorem SparseFirstPass.from_calls (C : ℕ) (gas : SparseFirstPass.Input C→ℕ)
    (fuel : ∀a,0<gas a)
    (run_ : DensePacketRing.Timed (SparseFirstPass.Item.source C)
      (fun a=>a.1.row a.2) (gas ∘ Sigma.fst)) :
    DensePacketRing.Timed (SparseFirstPass.Input.source (C:=C))
      (fun a=>a.winning.file) gas := by
  have framed:=run_.after ((copy _).first.both (constant _ [])).computes (fun a=>fuel a.1)
  have cnt:Num (SparseFirstPass.Input.prepared (C:=C)) SparseFirstPass.Input.n:=
    names_length (copy SparseFirstPass.Input.prepared).second
  have pos (a:SparseFirstPass.Input C):0<a.n:=by
    change 0<(2::candidates a.host.width a.sparsity).length;simp
  have gathered:=DensePacketRing.Timed.many SparseFirstPass.Input.n
    (fun a j=>pair (a.row j) []) cnt.computes pos fuel framed
  have all_:=gathered.congr_ SparseFirstPass.Input.all_rows
  have selected:=all_.after
    ((copy _).first.then_ (BestRowFile.ordinary.reindex SparseFirstPass.Input.bestInput)).computes fuel
  exact DensePacketRing.Timed.pre (SparseFirstPass.prepared C) selected fuel

theorem SparseSecondPass.from_calls (C : ℕ) (gas : SparseSecondPass.Input C→ℕ)
    (fuel : ∀a,0<gas a)
    (run_ : DensePacketRing.Timed (SparseSecondPass.Item.source C)
      (fun a=>a.1.row a.2) (gas ∘ Sigma.fst)) :
    DensePacketRing.Timed (SparseSecondPass.Input.source (C:=C)) SparseSecondPass.Input.answer gas := by
  have framed:=run_.after ((copy _).first.both (constant _ [])).computes (fun a=>fuel a.1)
  have cnt:Num (SparseSecondPass.Input.source (C:=C)) SparseSecondPass.Input.w:=
    OwnedTemplateFiles.count (fun a:SparseSecondPass.Input C=>OwnedTemplateFiles.Mark.file ∘ a.original.host.mark)
      (copy SparseSecondPass.Input.source).second.first.second.second
  have all_:DensePacketRing.Timed (SparseSecondPass.Input.source (C:=C)) (fun a=>OwnedTemplateFiles.table a.row) gas:=
    (DensePacketRing.Timed.many_all SparseSecondPass.Input.w
      (fun a j=>pair (a.row j) []) cnt fuel framed).congr_ SparseSecondPass.Input.all_rows
  exact all_.after (SparseSecondPass.finish C).computes fuel

end Paper7.NormalBarrier.Isolation
#print axioms Paper7.NormalBarrier.Isolation.SparseFirstPass.from_calls
#print axioms Paper7.NormalBarrier.Isolation.SparseSecondPass.from_calls
