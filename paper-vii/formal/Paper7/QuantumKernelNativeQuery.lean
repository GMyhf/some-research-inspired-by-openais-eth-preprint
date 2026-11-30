import Paper7.QuantumKernelNamedValues

/-! One fixed ordinary transducer for every original D1 address and
incident-spin word. It runs the packet plan and then performs the
selected local arithmetic on its actual signed operands. -/
set_option maxRecDepth 8192
noncomputable section
namespace Paper7.QuantumKernelNative
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumDoubledNames QuantumDoubled QuantumLocalArchive
open QuantumKernelRequest QuantumKernelLayout QuantumKernelPacked QuantumKernelPacket QuantumKernelRow QuantumKernelDispatch
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def L (q:Query s) (h:q.isLeft=true):Fin (lefts s q.i):=⟨q.address.val,of_decide_eq_true h⟩
def R (q:Query s) (h:q.isLeft≠true):Fin (rights s q.i):=⟨q.address.val-lefts s q.i,by
  have cap:=q.address.isLt;have not_:¬q.address.val<lefts s q.i:=fun t=>h (decide_eq_true t);omega⟩
def amplitude (q:Query false) (left:Bool) (j:Row q.i.gs q.i.x q.i.z):Data:=
  normal (QuantumMatrixPass.width (length q.i)) false (halfValue left (list_ q.i.gs q.i.x q.i.z)[j.val] (q.layer false))
def packet:(s:Bool)→Query s→Data
  | false,q=>if h:q.isLeft=true then amplitude q true (L q h) else amplitude q false (R q h)
  | true,q=>if h:q.isLeft=true then leftData q ((leftId q.i.gs q.i.x q.i.z q.i.J).symm (L q h))
    else rightData q ((rightId q.i.gs q.i.x q.i.z).symm (R q h))
theorem computed (s left:Bool) (q:Query s) (dir:q.isLeft=left):
    text_ ((cost vars).eval q.env) q.m q.medium.length (QuantumKernelDispatch.plan s left vars) q.env=(packet s q).packet:=by
  let v:=q.env;have ok:Valid q vars v:=initial q;let U:=(cost vars).eval v
  obtain ⟨w,len,wire,_⟩:=budget q vars v ok
  have addr:=(local_ q left vars v ok)
  cases s with
  | false=>
    cases left with
    | false=>
      have h:q.isLeft≠true:=by simp [dir]
      let a:=R q h
      rw [packet,dif_neg h];exact usual q false false (by decide) (Or.inl rfl) vars _ v U ok a addr len wire w.le
    | true=>
      rw [packet,dif_pos dir];exact usual q true false (by decide) (Or.inl rfl) vars _ v U ok (L q dir) addr len wire w.le
  | true=>
    cases left with
    | false=>
      have h:q.isLeft≠true:=by simp [dir]
      let eq_:=rightId q.i.gs q.i.x q.i.z;let a:=eq_.symm (R q h)
      have id_:q.localID true=(eq_ a).val:=by rw [show eq_ a=(R q h) from eq_.apply_symm_apply _];rfl
      rw [packet,dif_neg h];exact right_call q dir vars _ v U ok a (addr.trans id_) id_ len wire w.le
    | true=>
      let eq_:=leftId q.i.gs q.i.x q.i.z q.i.J;let a:=eq_.symm (L q dir)
      have id_:q.localID false=(eq_ a).val:=by rw [show eq_ a=(L q dir) from eq_.apply_symm_apply _];rfl
      rw [packet,dif_pos dir];exact left_call q vars _ v U ok a (addr.trans id_) len wire w.le
theorem transduced (s left:Bool):Prints (Query.source (s:=s)) (fun q=>text_ ((cost vars).eval q.env) q.m q.medium.length (QuantumKernelDispatch.plan s left vars) q.env):=by
  obtain ⟨D,o,f,C,e,clock,res⟩:=NativePhysicalSlots.Stream.physical (by decide:10≤252) .empty (QuantumKernelDispatch.plan s left vars) (cost vars) (cap vars)
  apply (framed s).raw clock;intro q
  have pos:0<(cost vars).eval q.env:=Nat.zero_le _ |>.trans_lt (budget q vars q.env (initial q)).1
  simpa only [cap_ q vars q.env (initial q)] using res q.env q.medium pos
theorem generated (s:Bool):Prints (Query.source (s:=s)) (fun q=>(packet s q).packet):=by
  apply chooseOn (Query.source (s:=s)) _ Query.isLeft (direction s)
  · exact ((transduced s true).reindex Subtype.val).congr (fun q=>computed s true _ q.property)
  · exact ((transduced s false).reindex Subtype.val).congr (fun q=>computed s false _ q.property)
theorem packet_width (s:Bool) (q:Query s):(packet s q).w=QuantumMatrixPass.width (length q.i):=by
  cases s with
  | false=>simp only [packet];split <;>rfl
  | true=>
    simp only [packet];split
    · unfold leftData;split <;>rfl
    · unfold rightData;split
      · rfl
      · unfold QuantumKernelTerminalPacket.D;split
        · rfl
        · split
          · rfl
          · split <;>rfl
theorem physical (s:Bool):Prints (Query.source (s:=s)) (fun q=>QuantumLocalArithmetic.words (QuantumMatrixPass.width (length q.i)) (packet s q).value):=by
  let src:=Query.source (s:=s);let h:=(prepared_files s).2 0
  have width:Prints src (fun q=>tally (packet s q).w):=by
    apply ((h.tallyAdd h).tallyAdd (constant src (tally 5))).congr
    intro q;rw [packet_width];simp only [tally];congr 1;change length q.i+length q.i+5=2*(length q.i+1)+3;omega
  have both:=width.both (generated s)
  exact (both.then_ (QuantumKernelPacket.output.reindex (packet s))).congr (fun q=>by change QuantumLocalArithmetic.words (packet s q).w _=_;rw [packet_width])
#print axioms physical
end Paper7.QuantumKernelNative
end
