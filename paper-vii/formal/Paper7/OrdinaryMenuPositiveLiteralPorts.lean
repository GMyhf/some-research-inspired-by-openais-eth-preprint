import Paper7.OrdinaryMenuPaddedLiteralReads
import Paper7.OrdinaryMenuProbeRename
import Paper7.NativeLocalDeformation

/-! Physical positive unit components named by the original filler
ordinal give the same two half-wires and both signed CNF tensors. -/
noncomputable section
namespace Paper7.NativeRename
open NativeNetwork NativePackets SourceHost
variable {R U:Type} [CommRing R] [Fintype U] {k a B:ℕ}

def Iso.then_ {N C D:Net R} (f:Iso N C) (g:Iso C D):Iso N D where
  edges:=f.edges.trans g.edges
  rows:=f.rows.trans g.rows
  cols:=f.cols.trans g.cols
  left w:=by rw [Equiv.trans_apply,g.left,f.left,Equiv.trans_apply]
  right w:=by rw [Equiv.trans_apply,g.right,f.right,Equiv.trans_apply]
  rowEval v x:=by rw [Equiv.trans_apply,g.rowEval,f.rowEval];rfl
  colEval v x:=by rw [Equiv.trans_apply,g.colEval,f.colEval];rfl

def positiveNames (N:Net R) (name:Fin k≃U):
    Iso (disjoint N (forced R U)) (disjoint N (MarkerHost.signed R (fun _:Fin k=>true))) where
  edges:=(Equiv.refl N.E).sumCongr (name.symm.prodCongr (Equiv.refl Bool))
  rows:=(Equiv.refl N.V).sumCongr (name.symm.prodCongr (Equiv.refl Bool))
  cols:=(Equiv.refl N.W).sumCongr name.symm
  left w:=by rcases w with w|⟨u,b⟩ <;>rfl
  right w:=by rcases w with w|⟨u,b⟩ <;>rfl
  rowEval v x:=by
    rcases v with v|⟨u,b⟩
    · rfl
    · cases b <;>rfl
  colEval v x:=by cases v <;>rfl

theorem physical_polynomial {N C:Net R} (e:Iso N C) (F:Packing N a B) (t:FinitePrecision.Word (a+1)):
    NativeLocalDeformation.polynomial (transport e F) t=NativeLocalDeformation.polynomial F t:=by
  unfold NativeLocalDeformation.polynomial
  rw [funext (left_probes e F),funext (right_probes e F)]
  rfl
end Paper7.NativeRename

namespace Paper7.OrdinaryMenuCore.Padded.LiteralPorts
open DefinitionalCNF OrdinaryPermissions CNFCloning SourceFormula SourceSeats SourceHost NativeRename NativeNetwork
open scoped Classical
variable {X R:Type} [Fintype X] [CommRing R] {k a r:ℕ} (S F:CNF X)
  (l:Nodes S→Word a r) (c:Position S→Word a r) (height_:ℕ)
  (name:Fin k≃Added (sideOwner S) l c height_)
local notation "ones₀" => (fun _:Fin k=>true)
abbrev positiveSource:=combined (sideOwner S) l c height_ (OrdinaryMenuPermission.signed (A:=R) S F)
abbrev positiveFile:=valued (R:=R) (host S ones₀) (OrdinaryMenuPermission.readSign (host S ones₀) (host F ones₀))
private abbrev literalMap:=
  (positiveNames (valued (R:=R) S (OrdinaryMenuPermission.readSign S F)) name).then_
    (ordinary S ones₀ (OrdinaryMenuPermission.readSign S F))

def positiveActual (eq_:incidences S=incidences F):
    Iso (positiveSource (R:=R) S F l c height_) (positiveFile (R:=R) (k:=k) S F) where
  edges:=(literalMap (R:=R) S F l c height_ name).edges
  rows:=(literalMap (R:=R) S F l c height_ name).rows
  cols:=(literalMap (R:=R) S F l c height_ name).cols
  left w:=(literalMap (R:=R) S F l c height_ name).left w
  right w:=(literalMap (R:=R) S F l c height_ name).right w
  rowEval v x:=by
    change (valued (R:=R) (host S ones₀) (OrdinaryMenuPermission.readSign (host S ones₀) (host F ones₀))).lval _ _=_
    rw [signs_from_file S F ones₀ eq_]
    exact (literalMap (R:=R) S F l c height_ name).rowEval v x
  colEval v x:=by
    change (valued (R:=R) (host S ones₀) (OrdinaryMenuPermission.readSign (host S ones₀) (host F ones₀))).rval _ _=_
    rw [signs_from_file S F ones₀ eq_]
    exact (literalMap (R:=R) S F l c height_ name).colEval v x

theorem positive_old_wire (eq_:incidences S=incidences F) (p:CNFCloning.Position S) (b:Bool):
    (positiveActual (R:=R) S F l c height_ name eq_).edges (.inl (p,b))=(occurrence S ones₀ p,b):=rfl
theorem positive_old_clause (eq_:incidences S=incidences F) (i:Fin S.length):
    (positiveActual (R:=R) S F l c height_ name eq_).rows (.inl (.inr i))=.inr (clause S ones₀ i):=rfl
end Paper7.OrdinaryMenuCore.Padded.LiteralPorts
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.positiveActual
#print axioms Paper7.OrdinaryMenuCore.Padded.LiteralPorts.positive_old_wire
#print axioms Paper7.NativeRename.physical_polynomial
