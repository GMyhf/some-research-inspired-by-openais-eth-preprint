import Paper7.NativeDfsHistoryTree
import Paper7.NativeDfsStackOrdinary
import Paper7.NativeDfsStackSpace
/-! Run the complete descent on the one physical stack routine, starting
from the seven original fields and the original local interface. The
ordinary postprocessor extracts U=0 in each jet layer and returns the
full original coefficient word. -/
noncomputable section
namespace Paper7.NativeDfsActive.History
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Control

private theorem finite_fee {α:Type} (P:α→ℕ→ℕ→Prop)
    (mono:∀r t a b,a≤b→P r t a→P r t b)
    (rs:List α) (each_:∀r∈rs,∃t W,P r t W):∃T W,∀r∈rs,∃u≤T,P r u W:=by
  induction rs with
  | nil=>exact ⟨0,0,by simp⟩
  | cons r rs ih=>
    obtain ⟨t,w,p⟩:=each_ r List.mem_cons_self
    obtain ⟨T,W,tail⟩:=ih (fun s hs=>each_ s (List.mem_cons_of_mem _ hs))
    refine ⟨max t T,max w W,?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with h|h
    · subst s;exact ⟨t,le_max_left ..,mono r t _ _ (le_max_left ..) p⟩
    · obtain ⟨u,hu,run_⟩:=tail s h
      exact ⟨u,hu.trans (le_max_right ..),mono s u _ _ (le_max_right ..) run_⟩

theorem executed (node:Routine):∃Z:Decider,∃o:Fin Z.k,∀{s y:Word}
    (_:Nonempty (Evaluation (Allows node) s y)),∃t W,FileCall.Returns Z o (Fields.word s) (Fields.word y) t W:=by
  classical
  obtain ⟨engine,A,e,real⟩:=kernel node
  obtain ⟨Z,o,B,k,walk⟩:=StackFile.ordinary engine.device engine.out
  refine ⟨Z,o,?_⟩
  intro s y ⟨ev⟩
  let permits:=fun (r:Response) t w=>Allows node r.caller r.event→engine.takes r.caller r.event.code t w
  obtain ⟨T,W,steps⟩:=finite_fee permits (fun r t a b h run_ ins=>space_mono (run_ ins) h)
    (ev.events []) (by
      intro r _
      by_cases h:Allows node r.caller r.event
      · obtain ⟨t,w,tr⟩:=h
        obtain ⟨u,_,run_⟩:=real tr
        exact ⟨u,_,fun _=>run_⟩
      · exact ⟨0,0,fun impossible=>False.elim (h impossible)⟩)
  let M:=ev.width+y.length
  let extent:=(ev.depth+1)*(2*M+2)
  have final_:y.length≤extent:=by
    have bound:2*M+2≤extent:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _)
    dsimp only [M] at bound
    omega
  obtain ⟨u,_,ret⟩:=walk ev extent T W final_ (ev.physical_extent M (Nat.le_add_right ..))
    (by intro r mem ins;obtain ⟨t,ht,run_⟩:=steps r mem;exact ⟨t,ht,run_ ins⟩)
  exact ⟨u,_,ret⟩

theorem original (D:Decider) (d:Fin D.k) (C:ℕ):∃Z:Decider,∃o:Fin Z.k,∀(h:Direct.Problem) (T W:ℕ),
    RootBounds h.g C→h.valid D d T W→∃t w,FileCall.Returns Z o (Fields.word h.source)
      (Fields.word h.answer) t w:=by
  obtain ⟨node,tree⟩:=evaluation D d C
  obtain ⟨S,b,go⟩:=executed node
  have boot:Prints Direct.Problem.source (fun h=>wrap .node h.g.start.source):=
    wrapped .node (OriginalGraph.boot.reindex Direct.Problem.g)
  obtain ⟨Z,o,P,e,end_⟩:=callback boot Direct.Problem.exported S b
  refine ⟨Z,o,?_⟩
  intro h T W root valid
  obtain ⟨t,w,ran⟩:=go (tree (seed h) T W (seed_legal h root) root valid)
  rw [seed_file] at ran
  obtain ⟨u,_,complete⟩:=end_ h t w ran
  exact ⟨u,_,complete⟩

end Paper7.NativeDfsActive.History
#print axioms Paper7.NativeDfsActive.History.original
