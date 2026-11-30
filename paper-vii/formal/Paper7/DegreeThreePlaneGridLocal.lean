import Paper7.DegreeThreePlaneGridXor
import Paper7.DegreeThreePlaneGridDiamond

/-! The full four-original-edge, eight-boundary-port instance of the
figure-8 replacement has a concrete table, obtained by the original
four crossbar splits and five actual exclusive-or steps. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
open PlaneCross
open scoped Classical
variable {L:Type}
def compileCode (C:Code L):(ps:List (Wired.Pair L))→Code L
  | []=>C
  | p::ps=>compileCode (xorCode C p.val.1 p.val.2) ps
def compileView {W:Wired L} {C:Code L} (R:View W C):(ps:List (Wired.Pair L))→View (W.compile ps) (compileCode C ps)
  | []=>R
  | p::ps=>compileView (xorView R p) ps

namespace Patch
def boundary:Graph (Fin 8) (Fin 4) where
  src j:=⟨2*j.val,by have:=j.isLt;omega⟩
  dst j:=⟨2*j.val+1,by have:=j.isLt;omega⟩
def outside:Wired (Fin 4):=⟨Fin 8,Fin 4,inferInstance,inferInstance,boundary,Function.Embedding.refl _⟩
def ports:Code (Fin 4):=⟨8,4,fun e=>2*e,fun e=>2*e+1,fun e=>decide (e<4),Fin.val⟩
def rootView:View outside ports:=⟨Fin.val,Fin.val,Fin.val_injective,Fin.val_injective,Fin.isLt,Fin.isLt,
  fun e=>decide_eq_true e.isLt,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩
def firstPair:Wired.Pair (Fin 4):=⟨(0,1),by decide⟩
abbrev X:=XorGraph.Edges (0:Fin 4) 1
def spineCode:Code X:=allCode (xorView rootView firstPair)
def spineView:View (PlaneCross.spine boundary 0 1) spineCode:=allView (xorView rootView firstPair)
def top:X:=.inl ⟨2,by decide⟩
def bottom:X:=.inl ⟨3,by decide⟩
private theorem top_eq:XorGraph.transport (0:Fin 4) 1 2=top:=by
  rw [XorGraph.transport,dif_neg (by decide : (2:Fin 4)≠0),dif_neg (by decide : (2:Fin 4)≠1)];rfl
private theorem bottom_eq:XorGraph.transport (0:Fin 4) 1 3=bottom:=by
  rw [XorGraph.transport,dif_neg (by decide : (3:Fin 4)≠0),dif_neg (by decide : (3:Fin 4)≠1)];rfl
def code:Code (Series.Labels X 4):=compileCode (deckCode spineCode (tracks 0 1) 4) (Five.pairs top bottom)
def original:View (PlaneCross.graph boundary 0 1 2 3) code:=by
  unfold PlaneCross.graph Five.output
  rw [top_eq,bottom_eq]
  exact compileView (deckView spineView (tracks 0 1) 4) (Five.pairs top bottom)
theorem dimensions:code.n=64 ∧ code.m=104:=by decide
end Patch
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Patch.original
