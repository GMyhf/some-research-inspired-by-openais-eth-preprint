import Paper7.NormalBarrierSparseLearnUpdates
import Paper7.NativeDfsFileCallback

noncomputable section
namespace Paper7.NormalBarrier.SparseLearner
open LowWeight LowWeight.Physical
open SparseRecognition (Support)
open NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem after_:Prints response output:=by
  have pair_:Prints response (fun a:Case=>pair [flag a] (input a)):=copy response
  have bit:=pair_.first
  have incoming:=pair_.second.then_ (dropOne (fun _:Case=>false) state)
  have H:=open_state id incoming
  have old:Prints response (fun a:Case=>true::found a.cur.terms):=((H.number 4).both H.rows_).tag true
  have newly:Prints response (fun a:Case=>true::found (reported a.cur)):=by
    have count:Prints response (fun a:Case=>tally (reported a.cur).length):=
      ((H.number 4).successor).congr (fun a=>by simp [reported,id,numbers])
    exact (count.both (appended H)).tag true
  let trial:=NativeDfsLeaf.MaskFile.choose bit (probed H |>.tag false) old
  have nofuel:Prints response (fun a:Case=>[decide (a.cur.fuel=0)]):=zero_flag (H.number 2)
  let global_:=NativeDfsLeaf.MaskFile.choose nofuel old trial
  let pinned_:=pinned H flag bit |>.tag false
  have below_:Prints response (fun a:Case=>[decide (a.cur.fuel<2)]):=below (H.number 2) (constant response (tally 2))
  let valid:=NativeDfsLeaf.MaskFile.choose below_ newly (restarted H |>.tag false)
  let check_:=NativeDfsLeaf.MaskFile.choose bit valid (constant response (true::found ([]:List (Support 0))))
  apply (NativeDfsLeaf.MaskFile.choose H.probe global_ (NativeDfsLeaf.MaskFile.choose H.pin pinned_ check_)).congr
  intro a;cases ph:a.cur.phase with
  | probe=>
    by_cases e:a.cur.fuel=0 <;>cases yes:flag a <;>simp [output,next,advance,encode,ph,e,yes]
  | pin=>simp [output,next,advance,encode,ph]
  | confirm=>
    by_cases e:a.cur.fuel<2 <;>have eq:(a.cur.fuel≤1) ↔ a.cur.fuel<2:=by omega
    all_goals cases yes:flag a <;>simp [output,next,advance,encode,ph,e,eq,yes,found,masks]

theorem actual_step:∃D:Decider,∃o:Fin D.k,∃K e:ℕ,∀a:Case,
    let W:=K*((input a).length+1)^e;let B:=CapacityPatternsFinite.volume a.w (radius a)
    ∃t≤B*W,NativeDfsControl.FileCall.Returns D o (Fields.word (input a)) (Fields.word (output a)) t W:=by
  obtain ⟨E,r,A,i,actual⟩:=SparseResidual.ordinary
  obtain ⟨D,o,K,e,call⟩:=callback before after_ E r
  obtain ⟨P,p,F,d,printed⟩:=before.returns
  let gen:=fun n:ℕ=>F*(n+1)^d
  let fee:=fun n:ℕ=>K*(n+1+1)^e+A*(n+gen n+1)^i
  have poly:PolyBound fee:=by
    dsimp only [gen,fee];repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨H,j,price⟩:=poly
  refine ⟨D,o,H,j,?_⟩;intro a
  let n:=(input a).length;let x:=query a;let B:=CapacityPatternsFinite.volume a.w (radius a)
  let W:=H*(n+1)^j;let room:=A*(x.1+1)^i;let overhead:=K*(n+1+1)^e
  obtain ⟨p0,pt,pre⟩:=printed a
  have bound:x.1≤n+gen n:=by
    have b:=Decoder.size (show Decoder.At P p (Fields.word (input a)) (Fields.word (Fields.bits x)) (gen n)
      from ⟨p0,pt,pre.1,pre.2.1,pre.2.2.1⟩)
    rwa [Fields.word_bits] at b
  obtain ⟨u,clock,ret⟩:=actual a.C (testZ a.cur) a.cur.O a.cur.terms.length (radius a) (atRow a.cur.terms)
  change NativeDfsControl.FileCall.Returns E r x (Fields.word [flag a]) u room at ret
  have rr:=ret;rw [←Fields.word_bits x] at rr
  obtain ⟨s,ht,end_⟩:=call a u room rr
  have room_:room≤A*(n+gen n+1)^i:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have total:overhead+room≤W:=(Nat.add_le_add_left room_ overhead).trans (price n)
  have positive:0<B:=(LowWeight.positive a.w (radius a)).trans_eq (LowWeight.visits ..)
  have taxes:=Nat.le_mul_of_pos_left overhead positive
  have h:u≤B*room:=clock
  change s≤overhead+u at ht
  have cost:s≤B*(overhead+room):=by rw [Nat.mul_add];omega
  exact ⟨s,cost.trans (Nat.mul_le_mul_left B total),space_mono end_ total⟩

end Paper7.NormalBarrier.SparseLearner
#print axioms Paper7.NormalBarrier.SparseLearner.after_
#print axioms Paper7.NormalBarrier.SparseLearner.actual_step

