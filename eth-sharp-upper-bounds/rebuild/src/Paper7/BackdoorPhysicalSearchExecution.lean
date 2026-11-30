import Paper7.BackdoorPhysicalSearchRound
import Paper7.BackdoorPhysicalSearchIndex

namespace Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search
open Scan CircuitBlocks.Boundary.BlockEntry NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open RankReduction.Physical.Walsh.Replay

theorem Bank.relength {l:Layout k} {p:Term k} {v:Fin k→ℕ} {L:Input n r} {ds es:List (Fin 3)} (f:Bank l p v L ds)
    (len:ds.length=es.length):Bank l p v L es:=by
  refine ⟨⟨f.N,f.S,f.height.trans len,f.table_,f.allow,?_,?_,f.free⟩,f.positive,f.termsStart,f.allowStart,f.termsEnd,f.allowEnd,
    f.onePos,?_,?_⟩ <;>rw [←len] <;>first |exact f.ones|exact f.twos|exact f.twoPos|exact f.bookEnd

def pass (l:Layout k) (p:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):ℕ→ℤ→Bool:=iterateRows ((runRound l p).rows v) m
theorem deck (l:Layout k) (p:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (b:ℕ)
    (fit:Bank l p v L (Trits.word b 0)) (src:DataBits l v m L A (Trits.word b 0)) (j:ℕ) (bound:j<3^b):
    DataBits l v (pass l p v m j) L A (Trits.word b j):=by
  induction j with
  | zero=>exact src
  | succ j ih=>
    have low:j<3^b:=by omega
    have f:=fit.relength ((Trits.length_word b 0).trans (Trits.length_word b j).symm)
    have step_:=processed l p v (pass l p v m j) L A (Trits.word b j) f (ih low)
    have e:=(Trits.state b j low).2;rw [if_neg (by omega)] at e
    exact e ▸ step_.2.2.1

theorem visit (l:Layout k) (p:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (b j:ℕ)
    (fit:Bank l p v L (Trits.word b 0)) (src:DataBits l v m L A (Trits.word b 0)) (bound:j<3^b):
    let out:=pass l p v m (j+1);let ans:=result L A (Trits.word b j)
    out 0=(ans.1 || decide (j+1=3^b)) ∧ Register l v out ans:=by
  let ds:=Trits.word b j
  have s:=processed l p v (pass l p v m j) L A ds (fit.relength ((Trits.length_word b 0).trans (Trits.length_word b j).symm))
    (deck l p v m L A b fit src j bound)
  exact ⟨s.1.trans (congrArg (fun x=> (result L A ds).1 || x) (Trits.state b j bound).1),s.2.1⟩

theorem executed (l:Layout k) (p:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:Input n r) (A:Support n) (b:ℕ)
    (fit:Bank l p v L (Trits.word b 0)) (src:DataBits l v m L A (Trits.word b 0)):
    ∃j<3^b,let w:=Trits.word b j;let ans:=result L A w;let run_:=pass l p v m
      (∀i < j,run_ (i+1) 0=false) ∧ run_ (j+1) 0=true ∧ Register l v (run_ (j+1)) ans ∧
      (ans.1=true ↔ ∃B:Support n,B⊆A ∧ B.card≤b ∧ Low L B) ∧
      (ans.1=true→ans.2⊆A ∧ ans.2.card≤b ∧ Low L ans.2):=by
  obtain ⟨j,small,prior,last⟩:=stop_index (3^b) (pow_pos (by decide) _) (fun jj=>(result L A (Trits.word b jj)).1)
  have final_:=visit l p v m L A b j fit src small
  refine ⟨j,small,?_,?_,final_.2,final_status L A b j small prior last,?_⟩
  · intro i hi;rw [(visit l p v m L A b i fit src (hi.trans small)).1,prior i hi,decide_eq_false (by omega),Bool.false_or]
  · rw [final_.1,Bool.or_eq_true,decide_eq_true_eq];exact last
  · intro ok;simpa only [Trits.length_word] using trial_valid L A (Trits.word b j) ok

end Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search.executed
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Explicit.Search.deck
