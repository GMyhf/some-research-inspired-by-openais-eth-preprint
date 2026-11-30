import Paper7.NativeValueOuterVerifier
import Paper7.CircuitOracleRelativeLocal
import Paper7.OraclePostprocessCall

/-! Real relative file computations may finish with ordinary arithmetic.
An ordinary machine embeds on its original physical tapes, and a false
oracle can be erased even when the queried word contains trailing zeros. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages WordSimulation.MultiTape

theorem Relative.ordinary {α:Type} (A:Files.Word→Bool) {src out:α→Files.Word}
    (h:Computes src out):Relative A src out:=by
  obtain ⟨D,o,B,e,ok⟩:=h
  let M:=Complexity.localMachine D
  refine ⟨_,_,M,o.castAdd 2,B,e,?_⟩
  intro a;obtain ⟨t,ht,halt,zero,cells,_⟩:=ok a
  let x:=Fields.word (src a)
  let S:=M.execute A 0 (M.initial x) t
  have view:Placement.restrict (leftLayout D.k 2) (.refl 2) S=run D.machine (D.initial x) t:=by
    rw [show S=run (extended D 2).machine ((extended D 2).initial x) t from Complexity.local_run D A t 0 _]
    exact (Placement.run_exact ..).trans (congrArg (fun c=>run D.machine c t) (extended_start D 2 x))
  refine ⟨t,ht,(Complexity.local_observed D A x t halt).1,?_,?_⟩
  · exact (congrArg (fun c=>Config.head c o) view).trans zero
  · intro z b;exact (congrArg (fun c=>Config.tape c o z b) view).trans (cells z b)

theorem Relative.erased {α:Type} {src out:α→Files.Word}
    (h:Relative (fun _=>false) src out):Prints src out:=by
  obtain ⟨q,k,M,o,B,e,ok⟩:=h
  let D:=Preparation.binary M
  have first:Prints src (fun a=>Capped.wordAt D o B e (Fields.word (src a))):=by
    simpa only [Function.comp_def,Fields.bits_word] using
      (Capped.all_inputs D o B e).reindex (fun a=>Fields.word (src a))
  apply first.congr;intro a;obtain ⟨t,ht,halt,zero,cells⟩:=ok a
  let x:=Fields.word (src a);let state:=run D.machine (D.initial x) t
  have eq:M.execute (fun _=>false) 0 (M.initial x) t=state:=erased_execute M _ t 0
  have stop:D.stopped state:=by
    change (erase M).table[code (read state)]=none
    rw [←eq]
    exact (erased_table M _).trans (congrArg eraseCommand halt)
  exact (Capped.legal (y:=Fields.word (out a)) ⟨t,ht,stop,
    (congrArg (fun c=>c.head o) eq).symm.trans zero,
    fun z b=>(congrArg (fun c=>c.tape o z b) eq).symm.trans (cells z b)⟩).trans (Fields.bits_word _)

theorem OneRound.size {α:Type} {A:Files.Word→Bool} {src out:α→Files.Word} (h:OneRound A src out):
    ∃B e:ℕ,∀a,(out a).length≤B*((src a).length+1)^e:=by
  obtain ⟨calls,made,ok⟩:=h;obtain ⟨B,e,hb⟩:=made.size_bound
  refine ⟨B,e,?_⟩;intro a;rw [←ok,List.length_map]
  exact (Batch.query_cost (calls a)).2.trans (hb a)

theorem OneRound.after {α:Type} {A:Files.Word→Bool} {src mid out:α→Files.Word}
    (first:OneRound A src mid) (last_:Computes mid out):Relative A src out:=by
  obtain ⟨L,l,len⟩:=first.size
  obtain ⟨q,k,M,o,B,b,ok⟩:=first.runs
  obtain ⟨D,i,C,c,over⟩:=last_
  have fee:PolyBound (fun n=>B*(n+1)^b+1+C*(L*(n+1)^l+1)^c):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.pow|apply PolyBound.mul|apply PolyBound.add
  obtain ⟨K,d,pay⟩:=fee
  refine ⟨_,_,Postprocess.call M o D,Preparation.slot o i,K,d,?_⟩
  intro a;obtain ⟨t,ht,halt,head,cells⟩:=ok a
  obtain ⟨v,hv,done_,zero,bytes,_⟩:=over a
  obtain ⟨u,hu,he,_,tapes⟩:=Postprocess.called M o D A (Fields.word (src a)) (Fields.word (mid a))
    t v halt head cells done_
  have cap:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right (len a) 1) c)
  have bound:=pay (src a).length
  change _≤K*((src a).length+1)^d at bound
  dsimp only at bound
  refine ⟨u,?_,he,(tapes i).1.trans zero,?_⟩
  · exact hu.trans ((Nat.add_le_add (Nat.add_le_add_right ht 1) (hv.trans cap)).trans bound)
  · intro z b;exact (congrArg (fun T=>T z b) (tapes i).2).trans (bytes z b)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.OneRound.after
#print axioms Paper7.NativeValueOracle.Relative.erased
