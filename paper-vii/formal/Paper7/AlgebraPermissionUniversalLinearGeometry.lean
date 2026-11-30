import Paper7.AlgebraPermissionUniversalRealignedCNF
import Paper7.AlgebraPermissionUniversalAugmentedDegree
import Paper7.AlgebraPermissionUniversalLinearRanges
import Paper7.AlgebraPermissionUniversalMeasuredAllocation

/-! A legal short-word layout measured from the actual augmented
signed-clause list. The only chosen data are row labels, bundle labels,
and actual occupied segments. -/
set_option maxHeartbeats 1600000
namespace Paper7.PermissionUniversalLinearGeometry
open DefinitionalCNF CNFCloning SourceFormula SourceSeats ExposureSeats PermissionUniversalAugmentedSize
  PermissionUniversalLinearRanges PermissionUniversalAugmentedDegree
open scoped Classical
attribute [local instance] Classical.propDecidable PermissionUniversalAugmentedDegree.rowFiber
theorem card_transport {X:Type} (i j:Fintype X) {d:ℕ} (h:@Fintype.card X i≤d):@Fintype.card X j≤d:=by
  have eq:=Subsingleton.elim i j;cases eq;exact h

variable {V:Type} [Fintype V] (F:CNF V) (n:ℕ)
noncomputable abbrev aug:=PermissionUniversalAuxCNF.actual F (pairs n)
noncomputable abbrev groupOf:=group F (pairs n)

structure Geometry where
  row:Nodes (aug F n)→Word (k F n+2) 64
  col:Position F→Word (k F n+2) 64
  slot:Position (aug F n)×Bool↪Segment (k F n) 64 (b F n)
  left:∀v,row v 0=0
  right:∀u,col u 0=0
  leftOne:∀v,row v 1=0
  rightOne:∀u,col u 1=0
  good:∀e,Core (cell (seat (slot e) 0))
  load:∀e,cell (seat (slot e) 0)=(row (sideOwner (aug F n) e),col (group F (pairs n) e.1))

theorem nonempty (small:∀v,Fintype.card (Fiber F v)≤3) (three:∀C∈F,C.length≤3) (many:n≤old F):
    Nonempty (Geometry F n):=by
  classical
  let G:=aug F n
  let δ:=degree_ n
  have lo:3≤δ:=by dsimp only [δ,degree_,length_];have z:=selected n;unfold length_ at z;omega
  have hl:∀v,Fintype.card {e:Position G×Bool //sideOwner G e=v}≤δ:=fun v=>(rows F (pairs n) small three v).trans lo
  have hr:∀u,Fintype.card {q:Position G×Bool //group F (pairs n) q.1=u}≤δ:=by
    intro u;rw [bundles];dsimp only [δ,degree_,length_];omega
  have size:Fintype.card (Position G×Bool)=m1 F n:=by dsimp only [G,aug,m1];rw [Fintype.card_prod,Fintype.card_bool];omega
  have chosen:=PermissionUniversalMeasuredAllocation.choose (sideOwner G) (group F (pairs n)) 0 0 (s1 F n) (m1 F n) δ size
    (fun v=>card_transport (rowFiber G v) (Subtype.fintype (fun e:Position G×Bool=>sideOwner G e=v)) (hl v)) hr (ranges F n many).1
  obtain ⟨l,c,ρ,hl0,hc0,hl1,hc1,core,load⟩:=chosen
  exact ⟨⟨l,c,ρ,hl0,hc0,hl1,hc1,core,load⟩⟩

noncomputable abbrev column (g:Geometry F n) (u:Position (aug F n)):=g.col (group F (pairs n) u)

theorem coherent (g:Geometry F n) (t:Position F×PermissionUniversalAux.Target (2*pairs n)):
    column F n g (PermissionUniversalRealignedCNF.links F (pairs n) (t,false)).1=
    column F n g (PermissionUniversalRealignedCNF.links F (pairs n) (t,true)).1:=by
  dsimp only [column,group];rw [PermissionUniversalRealignedCNF.within,PermissionUniversalRealignedCNF.within]

theorem size:Fintype.card (Seat (k F n+2) 64 (b F n))=m F n:=by
  have q:=PermissionUniversalLinearSize.powers (s1 F n) (m1 F n)
  rw [show k F n+2=span F n from Nat.sub_add_cancel q.1]
  exact PermissionUniversalSchedule.seat_mass _ _ q.2.1

#print axioms nonempty
#print axioms coherent
#print axioms size
end Paper7.PermissionUniversalLinearGeometry
