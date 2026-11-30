import Paper7.OrdinaryMenuFillRaw
import Paper7.OrdinaryMenuFreshOrder

/-! The complete parity-correction, filler and signed marker array is
fixed by the old numbered graph and its public level. The sign at each
position is the one used by the actual literal CNF completion. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
open SourceSeats SourceFormula SourceFilling NativeGraphLabels NativePhysicalSlots
open OrdinaryMenuCore.Padded MarkerHost

def filling (g:LabelFiles.Graph) (level:ℕ) : FillFiles.Data:=
  ⟨g.a,64,fun r c=>Packing.load (graphTag g.x g.y g.a) (r,c),
    height g.a (OrdinaryMenu.baselineQuarter g.a (OrdinaryMenu.batches level g.a))⟩

theorem filling_source (p:Formula):fill p=filling (old p) (lam p):=by
  apply congrArg (fun loads=>FillFiles.Data.mk (ar p) 64 loads (baseHeight p))
  exact funext (fun r=>funext (fun c=>counted p r c))

def markerWord (a h:ℕ):List Bool:=List.ofFn (fun i=>MarkerHost.polarity ((unitNames a h).name i))
def forcedWord (p:Formula):List Bool:=List.ofFn (fixed p.F (rows p) (cols p) (completionOrder (h:=blocks p) p.F (rows p) (cols p)).name)

private theorem append_parts {m n:ℕ} (f:Fin (m+n)→Bool) (g:Fin n→Bool)
    (left:∀i:Fin m,f (i.castAdd n)=true) (right:∀i:Fin n,f (Fin.natAdd m i)=g i):
    List.ofFn f=List.replicate m true++List.ofFn g:=by
  rw [List.ofFn_add]
  apply congrArg₂ List.append
  · exact (congrArg List.ofFn (funext left)).trans (List.ofFn_const m true)
  · exact congrArg List.ofFn (funext right)

theorem forced_source (p:Formula):forcedWord p=List.replicate (fill p).fresh true++markerWord (ar p) (blocks p):=
  append_parts _ _ (baseline_polarity (h:=blocks p) p.F (rows p) (cols p))
    (marker_polarity (h:=blocks p) p.F (rows p) (cols p))

theorem fixed_files (p q:Formula) (graph_:old p=old q) (clock:lam p=lam q):
    (fill p).raw=(fill q).raw ∧ forcedWord p=forcedWord q:=by
  have f:fill p=fill q:=(filling_source p).trans ((congrArg₂ filling graph_ clock).trans (filling_source q).symm)
  have a:ar p=ar q:=congrArg LabelFiles.Graph.a graph_
  have h:blocks p=blocks q:=congrArg₂ OrdinaryMenu.batches clock a
  exact ⟨congrArg FillFiles.Data.raw f,(forced_source p).trans ((congrArg₂ List.append
    (congrArg (fun z:FillFiles.Data=>List.replicate z.fresh true) f) (congrArg₂ markerWord a h)).trans (forced_source q).symm)⟩

#print axioms filling_source
#print axioms forced_source
#print axioms fixed_files
end Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
