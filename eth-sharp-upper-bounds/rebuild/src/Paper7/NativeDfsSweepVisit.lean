import Paper7.NativeDfsSweepTime
import Paper7.NativeDfsReplayVisit

/-! At a completed address, the word is observable on the real data
tape of this very traversal at a bounded intermediate machine time. -/
noncomputable section
namespace Paper7.NativeDfsBudget.Masked.Runtime
open Bank Hardware NativeGraphLabels NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Public NativeBinary
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay PermissionExposedPairStream

theorem live_prefix (ws:List ℕ) (n m i:ℕ) {s:Slot} {ss:List Slot} (at_:(stackStep ws)^[i] (pushRoot n m)=s::ss)
    (j:ℕ) (hj : Nat.le j i):(stackStep ws)^[j] (pushRoot n m)≠[]:=by
  have absorbing (t:ℕ):(stackStep ws)^[t] []=[]:=by induction t with | zero=>rfl | succ t ih=>rw [Function.iterate_succ_apply',ih];rfl
  intro e;rw [(Nat.sub_add_cancel hj).symm,Function.iterate_add_apply,e,absorbing] at at_;contradiction

theorem physical_address:∃C e:ℕ,∀{E ar:ℕ} (tag:Fin E→Class ar) (d:Fin ar) (n m i:ℕ) (s:Slot) (ss:List Slot),
    (stackStep (staticWeights tag d n))^[i] (pushRoot n m)=s::ss→ss.length=(staticWeights tag d n).length →
    let v:=env_ tag d n m;let M:=physical sweep.producer;let I:=boot (sweep.input v) Seed.blank
    let vram:=next tag d n m i;let mid:=rows 0 vram (grid.rows v);let ps:=pairs script (boundT.eval v) mid (endT.eval v) v
    let port:=(rear (5+sweep.recordPrinter.scratch)).slot 1
    ∃t≤(i+2)*(C*(scale tag d n m+1)^e),∃x:Original.Screened (symbols (labels tag) d) d.val n m,
      (WordSimulation.MultiTape.run M I t).head port=0 ∧ x.val.val=(digits ss).reverse ∧
      selected ps=addressFile (labels tag) d (Original.address (symbols (labels tag) d) x.val) (n+1).size ∧
      view (fun z=>(WordSimulation.MultiTape.run M I t).tape port z 0) (endT.eval v) (raw ps).length=raw ps:=by
  obtain ⟨C,e,visit⟩:=visited sweep
  refine ⟨C,e,?_⟩;intro E ar tag d n m i s ss state finish
  let v:=env_ tag d n m;let N:=scale tag d n m
  have vals (j:Fin 5):v j≤N:=by
    unfold v N env_ scale;generalize packets tag=B;generalize (2^ar:ℕ)=K;generalize (2^d.val:ℕ)=r
    fin_cases j <;>dsimp [input] <;>omega
  have again (j:ℕ) (lt:j < i):store tag d n m (j+1) 0=false:=
    Bool.eq_false_iff.mpr (fun yes=>live_prefix _ n m i state j lt.le ((stop_flag tag d n m j).mp yes))
  obtain ⟨t,fee,home,all_⟩:=visit v N vals Seed.blank i rfl again
  obtain ⟨x,match_,bytes,field⟩:=emitted tag d n m i s ss state finish
  refine ⟨t,fee,x,home,match_,bytes,?_⟩
  exact (congrArg (fun mem=>view mem (endT.eval v) _) (funext all_)).trans field

end Paper7.NativeDfsBudget.Masked.Runtime
#print axioms Paper7.NativeDfsBudget.Masked.Runtime.physical_address
