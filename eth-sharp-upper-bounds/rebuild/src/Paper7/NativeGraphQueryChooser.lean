import Paper7.NativeGraphQueryPortion

/-! Bind the true packet count and its bit length inside the larger
query printer, by reading the protected chooser's real final memory. -/
namespace Paper7.NativeGraphQuery
open NativeGraphEmbed NativeGraphTable NativeGraphProgram NativeGraphMeasure NativeGraphTrial NativeGraphLabels NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree PermissionBareRecordRelation

def widthCheck:Rel 9:=widthAt u.up.up u.up.up index.up index
def bindCount (args:Fin 7→Term k) (b:Term k) (body:Plan (k+2)):Plan k:=
  let L:=Family.Window.term args u
  bind_ L (placeRel (numPackets source).test (Family.Window.raise args) b.up)
     (bind_ L.up (placeRel widthCheck (Family.Window.raise (Family.Window.raise args)) b.up.up) body)

set_option maxHeartbeats 700000 in
theorem choose_count (args:Fin 7→Term k) (b:Term k) (body:Plan (k+2)) (v:Fin k→ℕ) (m s:ℤ→Bool) (C H N:ℕ)
    (x:Fin E→Fin V) (y:Fin E→Fin B) (dims:Family.Window.args args v=widths E V B a)
    (ready:Ready source (widths E V B a) s C a x y)
    (grid:Powers s (u.eval (widths E V B a)) (u.eval (widths E V B a)) C)
    (cap:H=b.eval v+C) (bytes:∀j:ℕ,j<C→m (b.eval v+j:ℕ)=s j)
    (fit:packets (graphTag x y a)<u.eval (widths E V B a)) (room:u.eval (widths E V B a)≤N):
    let P:=packets (graphTag x y a)
    text_ N m H (bindCount args b body) v=text_ N m H body (extend (extend v P) P.size):=by
  let sc:=widths E V B a;let P:=packets (graphTag x y a)
  let L:=Family.Window.term args u;let z:=extend v P
  have lv:L.eval v=u.eval sc:=(Family.Window.term_value ..).trans (congrArg (fun t=>u.eval t) dims)
  let r:=placeRel (numPackets source).test (Family.Window.raise args) b.up
  let width:=placeRel widthCheck (Family.Window.raise (Family.Window.raise args)) b.up.up
  have pk:= (counts_ source sc s C x y ready).2.2
  have yes (j:ℕ) (_:j<L.eval v):r.holds (extend v j) m H↔j=P:=by
    have h:=relocated (numPackets source).test (Family.Window.raise args) b.up (extend v j) m s C H
    simp only [Term.lifted,Family.Window.raise_value,dims] at h
    exact (h cap bytes).trans (pk.2 j)
  have width_ (j:ℕ) (lo:j<L.up.eval z):width.holds (extend z j) m H↔j=P.size:=by
    have h:=relocated widthCheck (Family.Window.raise (Family.Window.raise args)) b.up.up (extend z j) m s C H
    simp only [z,Term.lifted,Family.Window.raise_value,dims] at h
    apply (h cap bytes).trans
    have r:=measured_width u.up.up u.up.up index.up index (extend (extend sc P) j) s C
    simp only [Term.lifted,index_value] at r
    have small:j<u.eval sc:=by rwa [Term.lifted,lv] at lo
    exact r grid small.le fit.le
  have head_:=bound_choice L r (bind_ L.up width body) v m H N P (lv ▸ fit) (lv ▸ room) yes
  have lim:L.up.eval z=u.eval sc:=(Term.lifted ..).trans lv
  have tail_:=bound_choice L.up width body z m H N P.size (lim ▸ (Nat.size_le.mpr Nat.lt_two_pow_self).trans_lt fit) (lim ▸ room) width_
  exact head_.trans tail_

end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.choose_count
