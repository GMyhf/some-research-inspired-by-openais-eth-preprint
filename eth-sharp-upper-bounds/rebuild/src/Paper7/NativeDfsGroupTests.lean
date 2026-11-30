import Paper7.NativeDfsOwnershipRead
import Paper7.NativeDfsSplitRanks

/-! Boolean bounded relations on the chooser's actual output select
precisely the old vertices and parent half-edges of this child. -/
namespace Paper7.NativeDfsNetwork.Scan
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeGraphTable NativeGraphLabels NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open PermissionBarePhysicalField PermissionBareRecordRelation

def atValue (f:PermissionBarePhysicalField.Field k) (g:Term k):Rel k:=f.test.pull (Fin.lastCases g Term.var)
theorem at_value (f:PermissionBarePhysicalField.Field k) (g:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C z:ℕ)
    (h:Exact f v m C z):(atValue f g).holds v m C↔g.eval v=z:=by
  rw [atValue,Rel.pulled]
  have eq:Family.Window.args (Fin.lastCases g Term.var) v=extend v (g.eval v):=by
    funext j;refine Fin.lastCases ?_ (fun i=>?_) j
    · simp only [Family.Window.args,Fin.lastCases_last,extend]
    · simp only [Family.Window.args,Fin.lastCases_castSucc,Term.eval,extend]
  rw [eq];exact h.2 _

def vertexTest (P:Ports k) (b u d g i:Term k):Rel k:=atValue (extract (vertexWord P i) b u d) g
def sideTest (r:Bool) (P:Ports k) (b u d g i:Term k):Rel k:=atValue (extract (sideField r P i) b u d) g
def halfTest (P:Ports k) (b u d g i:Term k):Rel k:=
  let cut:Rel k:=.pure_ (less i (P.dims 0))
  .or (.and cut (sideTest false P b u d g i)) (.and (.not cut) (sideTest true P b u d g (i.minus (P.dims 0))))

noncomputable def rowGroup (x:Fin E→Fin V) (y:Fin E→Fin B) (d:Fin a) (v:Fin V):Fin 64:=finalWord x y (.inl v) d
noncomputable def colGroup (x:Fin E→Fin V) (y:Fin E→Fin B) (d:Fin a) (w:Fin B):Fin 64:=finalWord x y (.inr w) d
noncomputable def vertices (x:Fin E→Fin V) (y:Fin E→Fin B) (d:Fin a) (g:Fin 64):ℕ→Bool:=
  joined (flag (rowGroup x y d) g) (flag (colGroup x y d) g)
noncomputable def halfEdges (x:Fin E→Fin V) (y:Fin E→Fin B) (d:Fin a) (g:Fin 64):ℕ→Bool:=
  joined (flag (rowGroup x y d∘x) g) (flag (colGroup x y d∘y) g)

theorem vertex_test (P:Ports k) (b u d g i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m cap a x y) (hi:i.eval v<V+B)
    (D:Fin a) (G:Fin 64) (di:d.eval v=D.val) (gi:g.eval v=G.val) (grid:Powers m (b.eval v) (u.eval v) cap) (fits:W a≤u.eval v):
    (vertexTest P b u d g i).holds v m cap↔vertices x y D G (i.eval v)=true:=by
  rw [vertexTest,at_value _ _ _ _ _ _ (vertex_group P i b u d v m cap x y ready hi D di grid fits),gi]
  by_cases left_:i.eval v<V
  · let ptr:Fin V:=⟨i.eval v,left_⟩
    change (G.val=(groupWord x y ptr.val D).val)↔joined _ _ ptr.val=true
    rw [group_left,joined,if_pos left_,extendFlags,dif_pos left_,flag,decide_eq_true_eq]
    exact ⟨fun h=>(Fin.ext h).symm,fun h=>congrArg Fin.val h.symm⟩
  · let ptr:Fin B:=⟨i.eval v-V,by omega⟩
    have id_:i.eval v=V+ptr.val:=by dsimp [ptr];omega
    rw [show groupWord (a:=a) x y (i.eval v)=finalWord x y (.inr ptr) from id_ ▸ group_right x y ptr]
    change (G.val=_ )↔joined _ _ (i.eval v)=true
    rw [joined,if_neg left_,extendFlags,dif_pos ptr.isLt,flag,decide_eq_true_eq]
    exact ⟨fun h=>(Fin.ext h).symm,fun h=>congrArg Fin.val h.symm⟩

theorem edge_test (P:Ports k) (b u d g i:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (ready:Ready P v m cap a x y) (hi:i.eval v<E+E)
    (D:Fin a) (G:Fin 64) (di:d.eval v=D.val) (gi:g.eval v=G.val) (grid:Powers m (b.eval v) (u.eval v) cap) (fits:W a≤u.eval v):
    (halfTest P b u d g i).holds v m cap↔halfEdges x y D G (i.eval v)=true:=by
  let L:=sideTest false P b u d g i
  let R:=sideTest true P b u d g (i.minus (P.dims 0))
  simp only [halfTest,Rel.holds,less_]
  change ((i.eval v<(P.dims 0).eval v ∧ L.holds v m cap) ∨ (¬i.eval v<(P.dims 0).eval v ∧ R.holds v m cap))↔_
  rw [ready.sizes_.1]
  by_cases h:i.eval v<E
  · simp only [h,true_and,not_true_eq_false,false_and,or_false]
    let j:Fin E:=⟨i.eval v,h⟩
    dsimp only [L,sideTest]
    rw [at_value _ _ _ _ _ _ (edge_group false P i b u d v m cap x y ready j rfl D di grid fits),gi]
    change (G.val=(rowGroup x y D (x j)).val)↔joined _ _ j.val=true
    rw [joined,if_pos h,extendFlags,dif_pos h,flag,decide_eq_true_eq]
    exact ⟨fun e=>(Fin.ext e).symm,fun e=>congrArg Fin.val e.symm⟩
  · simp only [h,false_and,not_false_eq_true,true_and,false_or]
    let j:Fin E:=⟨i.eval v-E,by omega⟩
    have id_:(i.minus (P.dims 0)).eval v=j.val:=by change i.eval v-(P.dims 0).eval v=_;rw [ready.sizes_.1]
    dsimp only [R,sideTest]
    rw [at_value _ _ _ _ _ _ (edge_group true P _ b u d v m cap x y ready j id_ D di grid fits),gi]
    change (G.val=(colGroup x y D (y j)).val)↔joined _ _ (i.eval v)=true
    rw [joined,if_neg h,extendFlags,dif_pos j.isLt,flag,decide_eq_true_eq]
    exact ⟨fun e=>(Fin.ext e).symm,fun e=>congrArg Fin.val e.symm⟩
end Paper7.NativeDfsNetwork.Scan
#print axioms Paper7.NativeDfsNetwork.Scan.edge_test
