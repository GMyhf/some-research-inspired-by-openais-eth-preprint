import Paper7.NativeDfsMaskedWalk
import Paper7.NativeDfsLiveSheet
import Paper7.NativePhysicalObservations

/-! Each visit to a complete address supplies its own emitted bits.
The writer initializes its power table beyond the live frame store
and determines the output word width from the measured radix. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime
open Bank Hardware NativeGraphTable NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open PermissionExposedPairStream

def baseT:Term 5:=Micro.one N
def boundT:Term 5:=(((Q.plus (.var 0)).plus ((Term.constant 2).times (.var 2))).plus (.var 3)).plus (.constant 2)
def endT:Term 5:=PermissionExposedPublicPowers.top baseT boundT
def grid:Family 5:=PermissionExposedPublicPowers.family baseT boundT
def workT:Term 5:=Micro.one (.var 3)
def script:Plan 5:=chooseWidth baseT boundT workT
  (addressSheet baseT.up boundT.up index Q.up ((Term.var 0:Term 5).up) (((Term.constant 2).times (.var 2):Term 5).up) ((Term.var 3:Term 5).up))
def exporter:Family 5:=.seq grid (writer script boundT endT)

theorem stored (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ) (s:Slot) (ss:List Slot) (ram:ℤ→Bool)
    (state:(stackStep (staticWeights tag d n))^[i] (pushRoot n m)=s::ss) (finish:ss.length=(staticWeights tag d n).length)
    (pre:Represents (rad_ tag d n m) (staticWeights tag d n) (s::ss) ram):
    let v:=env_ tag d n m;let mid:=rows 0 ram (grid.rows v)
    let ps:=pairs script (boundT.eval v) mid (endT.eval v) v
    ∃x:Original.Screened (symbols (labels tag) d) d.val n m,x.val.val=(digits ss).reverse ∧
      selected ps=addressFile (labels tag) d (Original.address (symbols (labels tag) d) x.val) (n+1).size ∧
      view (rows 0 ram (exporter.rows v)) (endT.eval v) (raw ps).length=raw ps:=by
  let v:=env_ tag d n m;let q:=rad_ tag d n m;let b:=size q+1
  let U:=q+packets tag+2*2^d.val+n+2;let mid:=rows 0 ram (grid.rows v);let cap:=endT.eval v
  have qv:Q.eval v=q:=Q_eq ..;have bv:baseT.eval v=b:=by change N.eval v+1=_;exact congrArg (·+1) (N_eq ..)
  have uv:boundT.eval v=U:=by simp only [boundT,Term.plus,Term.eval,Bin.eval,Term.times_value,qv];rfl
  have reach:b≤cap:=by change _≤baseT.eval v+_;rw [bv];exact Nat.le_add_right _ _
  have space:size q≤cap:=(Nat.le_succ _).trans reach
  have pos:0<boundT.eval v:=by rw [uv];unfold U;omega
  have qu:q<U:=by unfold U;omega
  have work_:workT.eval v=n+1:=rfl
  have bs:(n+1).size≤n+1:=Nat.size_le.mpr Nat.lt_two_pow_self
  have nu:n+1<U:=by unfold U;omega
  obtain ⟨x,list⟩:=event tag d n m i state finish
  have fit:=iter_fits (root_ok tag d n m) i;rw [state] at fit
  obtain ⟨power,prior⟩:=power_grid baseT boundT v ram
  have reps:Represents q (staticWeights tag d n) (s::ss) mid:=by
    intro a ha;exact (congrArg (fun z=>z=true) (prior a (bv.symm ▸ (show a<b by dsimp [b];omega)))).to_iff.trans (pre a ha)
  have w:=written_sheet_general (ws:=staticWeights tag d n) (t:=s) (ss:=ss) baseT.up boundT.up index Q.up ((Term.var 0:Term 5).up) (((Term.constant 2).times (.var 2):Term 5).up)
    ((Term.var 3:Term 5).up) U (extend v (n+1).size) mid cap (labels tag) d x
  simp only [Term.lifted,index_value,Term.times_value,qv,uv] at w
  have rs:2*2^d.val=2^(d.val+1):=by rw [pow_succ,Nat.mul_comm]
  have bp:packets tag≤U:=by unfold U;omega
  have rp:2^(d.val+1)≤U:=by rw [←rs];unfold U;omega
  have np:n≤U:=by unfold U;omega
  have budget:NativePhysicalSlots.weight (symbols (labels tag) d) (Original.address (symbols (labels tag) d) x.val)≤n:=by
    let S:=symbols (labels tag) d;let A:=Original.address S x.val
    change NativePhysicalSlots.weight S A≤n
    rw [show NativePhysicalSlots.weight S A=SelectedRecurrence.weight S A from Finset.sum_comm]
    rw [←Original.list_weight,Original.original_list _ x];exact (Rectangle.feasible x.val).2.2
  have file_:=w fit reps space finish list.symm rfl rs rfl bp rp np (by simpa only [uv] using power)
    (bs.trans nu.le) (bs.trans nu.le) qu.le qu.le (Or.inr (budget.trans_lt (Nat.lt_succ_self n) |>.trans (Nat.size_le.mp le_rfl)))
  have sheet:text_ (boundT.eval v) mid cap script v=addressFile (labels tag) d (Original.address (symbols (labels tag) d) x.val) (n+1).size:=by
    apply (choose_width baseT boundT workT _ v mid cap power (by rw [work_,uv];exact nu)).trans
    rw [work_,uv];exact file_
  refine ⟨x,list,(chosen script (boundT.eval v) mid cap v pos).trans sheet,?_⟩
  simpa only [exporter,Family.rows,rows_append] using written script boundT endT v mid pos

theorem streamed (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ) (s:Slot) (ss:List Slot)
    (state:(stackStep (staticWeights tag d n))^[i] (pushRoot n m)=s::ss) (finish:ss.length=(staticWeights tag d n).length):
    let ram:=memory tag d n m (i+1);let v:=env_ tag d n m;let mid:=rows 0 ram (grid.rows v)
    let ps:=pairs script (boundT.eval v) mid (endT.eval v) v
    ∃x:Original.Screened (symbols (labels tag) d) d.val n m,x.val.val=(digits ss).reverse ∧
      selected ps=addressFile (labels tag) d (Original.address (symbols (labels tag) d) x.val) (n+1).size ∧
      view (rows 0 ram (exporter.rows v)) (endT.eval v) (raw ps).length=raw ps:=by
  apply stored tag d n m i s ss _ state finish
  have pre:=(prepared tag d n m i).2;rw [state] at pre;exact pre

end Paper7.NativeDfsBudget.Masked.Runtime
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.streamed
