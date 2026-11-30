import Paper7.CircuitFeedbackControllerSearch

namespace Paper7.CircuitBlocks.Feedback.Controller
open SharedCircuit TruthCNF CircuitEncoding Boundary Boundary.Source Boundary.BlockEntry NativeBinary CircuitLanguages.Preparation Matrix Evaluation
open QuadraticVerifier.RankReduction.Physical QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open Walsh.Replay

def outputBits (w count:ℕ) (present:Bool):List Bool:=present::BitStream.low (w+1) (if present then count else 0) []

theorem file_word (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (w count:ℕ) (present:Bool)
    (width:l.W.eval v=w) (pin:m ((flag l).eval v)=present) (digits:Number m ((total l).eval v) ((word l).eval v) (if present then count else 0)):
    view m ((flag l).eval v) ((outputWidth l).eval v)=outputBits w count present:=by
  have bits:=(Walsh.bit_view ..).mpr digits
  have eq:(word l).eval v=w+1:=congrArg (·+1) width
  change m ((flag l).eval v)::view m ((total l).eval v) ((word l).eval v)=_
  rw [pin,bits,eq];rfl

theorem absent_run (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g)
    (site:Site l v w g) (done_:Located l v m p o none) (count:ℕ):
    m 0=true ∧ view m ((flag l).eval v) ((outputWidth l).eval v)=outputBits w count false:=by
  have fit:=site.ordering.2.2.2.2
  refine ⟨done_.stop,file_word l v m w count false site.valid.wi done_.pin ?_⟩
  intro i;have hi:=i.isLt
  have bit:=done_.clear ((total l).eval v+i.val) (Nat.le_add_right ..) (by omega)
  simpa only [Bool.false_eq_true,if_false,Nat.zero_testBit] using bit

theorem accepted_run (l:Search.Layout k) (v:Fin k→ℕ) (m:ℤ→Bool) (p:Graph w g) (o:Fin g) (xs:List Bool)
    (site:Site l v w g) (found:Search.choice p (l.limit.eval v) (l.height.eval v)=some xs) (done_:Located l v m p o (some xs)):
    let I:=iterateRows ((program l).rows v) m;let n:=2^(l.height.eval v+l.limit.eval v)
    m 0=false ∧ (∀j<n,I (j+1) 0=decide (j+1=n)) ∧
    view (I n) ((flag l).eval v) ((outputWidth l).eval v)=outputBits w (Nat.card {x:Fin w→Bool//p.run (Gate.value x) o=true}) true:=by
  let X:=mask (Successor.subset_ w g xs);let s:=plan l;let K:=l.limit.eval v;let H:=l.height.eval v;let h:=2^H;let A:=2^K
  let rs:=(program l).rows v;let I:=iterateRows rs m
  obtain ⟨_,card,all_⟩:=Search.good_choice p K H found
  have cap:visible X≤K:=((Evaluation.shape p _ none).1).trans_le card
  have height (b):dimension p X b≤H:=((Evaluation.shape p _ b).2).trans_le (all_ b)
  have len:=Successor.word_length (w+g) K xs (List.mem_of_find?_eq_some found)
  let st:=zero_state l v m p o xs site len done_.frame (done_.holds _ rfl) done_.clear
  have marker:Active l v m:=⟨done_.found,done_.pin⟩
  obtain ⟨allStates,loops⟩:=Plan.steps s (word l) (total l) (tallies l) v m rs p X o (Active l v) marker st
    (fun z a r pin state aFit rFit=>count_step l v z p X o a r site state pin cap height aFit rFit)
  have eq:2^(l.height.eval v+l.limit.eval v)=h*A:=pow_add ..
  have final_:=allStates (h*A) (le_refl _)
  change s.State (word l) (total l) (tallies l) v (I (h*A)) p X o ((h*A)/h) ((h*A)%h) ∧ Active l v (I (h*A)) at final_
  obtain ⟨final_,pin⟩:=final_
  have pos:0<h:=Nat.two_pow_pos _
  have div_:(h*A)/h=A:=Nat.mul_div_cancel_left _ pos
  have mod_:(h*A)%h=0:=Nat.mul_mod_right ..
  rw [div_,mod_] at final_
  have number_:=Plan.final_count s (word l) (total l) (tallies l) v _ p X o final_ cap height
  rw [eq];exact ⟨done_.stop,loops,file_word l v _ w _ true site.valid.wi pin.2 number_⟩

theorem after (rs:List Row) (m:ℤ→Bool) (u v:ℕ):iterateRows rs m (u+v)=iterateRows rs (iterateRows rs m u) v:=by
  induction v with
  | zero=>rfl
  | succ v ih=>exact congrArg (fun z=>rows 0 z rs) ih

end Paper7.CircuitBlocks.Feedback.Controller
#print axioms Paper7.CircuitBlocks.Feedback.Controller.accepted_run
#print axioms Paper7.CircuitBlocks.Feedback.Controller.absent_run

