import Paper7.CircuitFeedbackRawRequest

namespace Paper7.CircuitBlocks.Feedback.Search.Raw
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CapacityPatternsFinite CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem bounded:
    ∃D:Decider,∃o:Fin D.k,∃K d:ℕ,∀{w g:ℕ} (p:Graph w g) (out:Fin g) (k h:ℕ),k≤w+g → h≤w →
    let x:=Fields.word (bare p out k h);let n:=cost p out;let space:=K*(n+1)^d
    ∃t,t≤(volume (w+g) k+1)*space ∧
      NativeDfsReplayExport.Saved (round original) original.found width D o x t space (result (w+g) (choice p k h)):=by
  obtain ⟨D,o,A,e,front⟩:=printer
  obtain ⟨B,j,finish⟩:=after_print [false] (round original) (.var 0) original.found width
  have pay:PolyBound (fun n=>A*(n+1)^e):=(PolyBound.constant A).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e)
  obtain ⟨K,d,all_⟩:=(PolyBound.constant B).mul ((pay.add (PolyBound.constant 1)).pow j)
  refine ⟨D,o,K,d,?_⟩;intro w g p out k h kb hb
  let xs:=source p out;let v:=values xs.length w g (Code.width w g) k h;let n:=cost p out
  let m:=memory (false::xs);let old:=iterateRows ((round original).rows v) m
  let x:=Fields.word (bare p out k h);let budget:=A*(n+1)^e;let z:=choice p k h
  obtain ⟨valid,raw,init,clear⟩:=shape p out k h
  obtain ⟨s,cap,more,done_,report⟩:=complete_ original v p m valid raw init
  obtain ⟨fits,print_⟩:=front p out k h kb hb
  obtain ⟨t,time_,saved⟩:=finish D o x v xs budget s fits rfl print_ clear more done_
  have len:∀a,z=some a→a.length=w+g:=fun a got=>Successor.word_length (w+g) k a (List.mem_of_find?_eq_some got)
  have stdout:view (old (s+1)) (original.found.eval v) (width.eval v)=result (w+g) z:=report_file original v _ (w+g) z len report
  have bound:B*(budget+1)^j≤K*(n+1)^d:=all_ n
  have limit:s+2≤volume (w+g) k+1:=Nat.succ_le_succ cap
  refine ⟨t,time_.trans (Nat.mul_le_mul limit bound),?_⟩
  change NativeDfsReplayExport.Saved _ _ _ D o x t (B*(budget+1)^j) (view (old (s+1)) _ _) at saved
  rw [stdout] at saved
  obtain ⟨alltime,halt,home,bits⟩:=saved
  refine ⟨?_,halt,home,bits⟩;intro u hu q
  have visits:=alltime u hu q
  have big:((B*(budget+1)^j:ℕ):ℤ)≤((K*(n+1)^d:ℕ):ℤ):=by exact_mod_cast bound
  exact ⟨(neg_le_neg big).trans visits.1,visits.2.trans big⟩

def originalInput (p:Graph w g) (o:Fin g) (k h:ℕ):=Fields.word (bare p o (min k (w+g)) (min h w))
def answer (p:Graph w g) (k h:ℕ):=choice p (min k (w+g)) (min h w)

theorem volume_clip (n k:ℕ):volume n (min k n)=volume n k:=by
  have eq:informationSet (Fin n) (min k n)=informationSet (Fin n) k:=by
    ext S;rw [mem_informationSet,mem_informationSet,le_min_iff]
    have cap:S.card≤n:=by simpa using S.card_le_univ
    exact ⟨And.left,fun hk=>⟨hk,cap⟩⟩
  have cc:=congrArg Finset.card eq
  simpa only [card_informationSet,Fintype.card_fin] using cc

theorem none_iff (p:Graph w g) (k h:ℕ):answer p k h=none ↔
    ¬∃S:Finset (Signal w g),S.card≤k ∧ ∀b,Fintype.card ((splitGraph p (mask S)).Priv b)≤h:=by
  rw [answer,absent];apply not_congr;constructor
  · rintro ⟨S,cut,ok⟩;exact ⟨S,cut.trans (min_le_left ..),fun b=>(ok b).trans (min_le_left ..)⟩
  · rintro ⟨S,cut,ok⟩
    have sig:S.card≤w+g:=by simpa only [Signal,Fintype.card_sum,Fintype.card_fin] using S.card_le_univ
    refine ⟨S,le_min cut sig,fun b=>le_min (ok b) ?_⟩
    rw [free_size]
    have cap:=List.length_filter_le (fun i:Fin w=> !mask S (.inl i) && decide (label p (mask S) (.inl i)=b)) (List.finRange w)
    simpa only [freeList,List.length_finRange] using cap

theorem some_valid (p:Graph w g) (k h:ℕ) {xs:List Bool} (yes:answer p k h=some xs):
    xs=Successor.data (mask (Successor.subset_ w g xs)) ∧ (Successor.subset_ w g xs).card≤k ∧
    ∀b,Fintype.card ((splitGraph p (mask (Successor.subset_ w g xs))).Priv b)≤h:=by
  obtain ⟨exact_,cut,ok⟩:=good_choice _ _ _ yes
  exact ⟨exact_,cut.trans (min_le_left ..),fun b=>(ok b).trans (min_le_left ..)⟩

/-- The circuit, its output pointer, and the two budgets occupy one actual
source tape. There is no mask or list of components on the input. -/
theorem original_file:
    ∃D:Decider,∃o:Fin D.k,∃K d:ℕ,∀{w g:ℕ} (p:Graph w g) (out:Fin g) (k h:ℕ),
    let n:=cost p out;let space:=K*(n+1)^d
    ∃t,t≤(volume (w+g) k+1)*space ∧
      NativeDfsReplayExport.Saved (round original) original.found width D o (originalInput p out k h) t space (result (w+g) (answer p k h)):=by
  obtain ⟨D,o,K,d,all_⟩:=bounded
  refine ⟨D,o,K,d,?_⟩;intro w g p out k h
  have run_:=all_ p out (min k (w+g)) (min h w) (min_le_right ..) (min_le_right ..)
  simpa only [volume_clip,originalInput,answer] using run_

end Paper7.CircuitBlocks.Feedback.Search.Raw
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.original_file
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.none_iff
#print axioms Paper7.CircuitBlocks.Feedback.Search.Raw.some_valid

