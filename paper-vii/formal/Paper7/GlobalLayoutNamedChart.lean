import Paper7.GlobalLayoutCompleteFile
import Paper7.NativeDfsChildNames
import Paper7.NativeValueAddressList

/-! Explicit encoding of an arbitrary legal root geometry in original
physical edge order. The packet/slot addresses are given at both ends.
Each retained node records all owner, local-port and padding addresses
and both public orientation symbols of each packet. -/
noncomputable section
namespace Paper7.GlobalLayout.NamedChart
open NativeDfsControl.Files NativeNetwork NativeShadow NativeDfsNetwork NativePackets NativeDfsSchedule
open NormalBarrier.QuotientRecovery
open scoped Classical

def sequence {n:ℕ} (f:Fin n→Word):Word:=FoldFiles.frames (List.ofFn f)
def nums {n:ℕ} (f:Fin n→ℕ):Word:=tuple f
variable {R:Type} [CommRing R] {N:Net R} (g:Frozen R N) {e v h:ℕ}
variable (edges:Fin e≃N.E) (left:Fin v≃N.V) (right:Fin h≃N.W)
def globalEdge (i:Fin e):Fin 4→ℕ:=
  let l:=g.F.rowWire.symm (edges i)
  let r:=g.F.colWire.symm (edges i)
  ![l.1.val,(g.F.P.rowSlot l.1 l.2).val,r.1.val,(g.F.P.colSlot r.1 r.2).val]

def localEdge (t:g.Point) (i:Fin e):Fin 8→ℕ:=
  let F:=g.F;let o:=g.views t;let x:=edges i
  let lp:=F.rowWire.symm x;let rp:=F.colWire.symm x
  let l:=(o.tiles.rowAt lp.1).symm lp.2;let r:=(o.tiles.colAt rp.1).symm rp.2
  let rg:=o.rg (N.left x);let cg:=o.cg (N.right x)
  ![l.1.val,l.2.val,r.1.val,r.2.1.val,r.2.2.val,(o.tiles.indices rp.1 r.1 r.2.1 r.2.2),
    ((g.padding t).row rg ((rowHalf F o rg).symm ⟨x,rfl⟩)).val,
    ((g.padding t).col cg ((colHalf F o cg).symm ⟨x,rfl⟩)).val]

def local_ (t:g.Point):Word:=
  pair (nums ![t.val.val,(g.padding t).capacity])
    (pair (sequence (fun i=>nums (![ (g.views t).rg (left i) |>.val ]:Fin 1→ℕ)))
      (pair (sequence (fun i=>nums (![ (g.views t).cg (right i) |>.val ]:Fin 1→ℕ)))
        (pair (sequence (fun k:Fin g.B=>nums ![(g.symbols t k false).val,(g.symbols t k true).val]))
          (sequence (fun i=>nums (localEdge g edges t i))))))

def file:Word:=pair (nums ![e,v,h,g.a,g.B,g.u]) (pair (sequence (fun i=>nums (globalEdge g edges i)))
    (sequence (fun j:Fin (Fintype.card g.Point)=>local_ g edges left right ((Fintype.equivFin g.Point).symm j))))

theorem rowAddress (i:Fin e):(globalEdge g edges i) 0=(g.F.rowWire.symm (edges i)).1.val ∧
    (globalEdge g edges i) 1=(g.F.P.rowSlot _ (g.F.rowWire.symm (edges i)).2).val:=⟨rfl,rfl⟩
theorem uniqueAddress (i j:Fin e) (same_:globalEdge g edges i=globalEdge g edges j):i=j:=by
  obtain ⟨I,sI⟩:=rowAddress g edges i;obtain ⟨J,sJ⟩:=rowAddress g edges j
  have l:=I.symm.trans ((congrFun same_ 0).trans J)
  have slot:=sI.symm.trans ((congrFun same_ 1).trans sJ)
  let a:=g.F.rowWire.symm (edges i);let b:=g.F.rowWire.symm (edges j)
  change (g.F.P.rowSlot a.1 a.2).val=(g.F.P.rowSlot b.1 b.2).val at slot
  have head:a.1=b.1:=Fin.ext l
  have ids:a=b:=by
    obtain ⟨k,x⟩:=a;obtain ⟨q,y⟩:=b
    change k=q at head;subst q
    exact congrArg (Sigma.mk k) (g.F.P.row_inj k (Fin.ext slot))
  exact edges.injective (g.F.rowWire.symm.injective ids)
end Paper7.GlobalLayout.NamedChart
#print axioms Paper7.GlobalLayout.NamedChart.uniqueAddress
