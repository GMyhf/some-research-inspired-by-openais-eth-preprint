import Paper7.CircuitLanguageCounterChoice
import Paper7.CircuitOracleTaggedScan
import Paper7.ReductionVerifierModel

/-! A finite-exception transducer has no slice advice. At each of its
finitely many short leaves the constant answer is computed by testing
every original certificate on the clocked original machine. A negative
leaf appends one empty, hence malformed, record to the conjunction. -/
namespace Paper7.CircuitLanguages.Preparation.Exceptions
open Relativized Counter ReductionLanguages WordSimulation.MultiTape

def test (V : Verifier) (c p : ℕ) (x : Input) :=
  let w:=c*(x.1+1)^p
  decide (∃y : Fin w→Bool,(WordSimulation.MultiTape.run V.decider.machine (V.decider.initial (pair x y)) (V.time x w)).register V.decider.accept=true)

theorem correct (V : Verifier) (c p : ℕ) (L : Language)
    (checks : ∀x,L x↔∃y : Fin (c*(x.1+1)^p)→Bool,Accepts V.decider (pair x y)) (x : Input) :
    test V c p x=true↔L x := by
  rw [checks]
  simp only [test,decide_eq_true_eq];exact exists_congr (fun y=>(V.accepts x y).symm)

def forward (r : ℕ) : Piece r:=.ofCode (Control.single (fun _=>⟨.right,fun _=>.stay,none⟩))
def fail (V : Verifier) (a e : ℕ) (w : Word) := if test V a e (Fields.word w) then [] else [false]
def code (V : Verifier) (a e r : ℕ) : ℕ→Word→Piece r
  | 0,_=>.write []
  | B+1,pre=>Control.choose (fun sn=>sn.present)
      (Control.choose (fun sn=>sn.value) ((forward r).thenDo (code V a e r B (pre++[true])))
        ((forward r).thenDo (code V a e r B (pre++[false])))) (.write (fail V a e pre))
def extra (V : Verifier) (a e B : ℕ) (pre tail : Word) := if tail.length<B then fail V a e (pre++tail) else []

theorem write_small (V : Verifier) (a e : ℕ) (pre : Word) : (fail V a e pre).length≤1 := by
  unfold fail;split <;>decide

theorem walks (V : Verifier) (a e r B : ℕ) (pre tail out : Word) (regs : Fin r→ℕ) (A : Word→Bool) :
    ∃t : Data r,Runs (code V a e r B pre) (Fields.word (pre++tail)) A ⟨pre.length,regs,out⟩ t (5*(B+1)) ∧
      t.word=out++extra V a e B pre tail := by
  induction B generalizing pre tail with
  | zero=>
    have path:=run_write [] (Fields.word (pre++tail)) A (⟨pre.length,regs,out⟩:Data r)
    exact ⟨_,run_more path (by decide),by simp [extra]⟩
  | succ B ih=>
    let s : Data r:=⟨pre.length,regs,out⟩
    let yes:=(forward r).thenDo (code V a e r B (pre++[true]))
    let no:=(forward r).thenDo (code V a e r B (pre++[false]))
    let inner_:=Control.choose (fun sn : Snap r=>sn.value) yes no
    let leaf_ : Piece r:=.write (fail V a e pre)
    cases tail with
    | nil=>
      have off : Control.guardAt (fun sn : Snap r=>sn.present) (Fields.word (pre++[])) s=false := by
        rw [List.append_nil];exact after_cell (Fields.word pre)
      have chosen:=Control.chosen_no (fun sn : Snap r=>sn.present) inner_ leaf_ (Fields.word (pre++[])) A s _ off
        (run_write (fail V a e pre) (Fields.word (pre++[])) A s)
      refine ⟨_,run_more chosen (by have:=write_small V a e pre;omega),?_⟩
      simp [extra,s]
    | cons b tail=>
      let x:=Fields.word (pre++b::tail)
      have hit:=Tagged.at_first pre tail b
      have on : Control.guardAt (fun sn : Snap r=>sn.present) x s=true:=hit.2
      have digit : Control.guardAt (fun sn : Snap r=>sn.value) x s=b:=hit.1
      have one:=Control.actual (fun _ : Snap r=>⟨.right,fun _=>.stay,none⟩) x A s
      have dest : Control.effect ⟨.right,fun _=>.stay,none⟩ s=⟨(pre++[b]).length,regs,out⟩:=by
        simp [Control.effect,s,Move.int,Move.code,displacement,Move.nat]
      change Runs (forward r) x A s (Control.effect _ s) 1 at one
      rw [dest] at one
      obtain ⟨t,rec_,val⟩:=ih (pre++[b]) tail
      have pair : Fields.word ((pre++[b])++tail)=x:=by simp [x]
      rw [pair] at rec_
      have both:=run_join one rec_
      have pick : Runs inner_ x A s t (1+(1+1+5*(B+1))) := by
        cases h:b with
        | false=>exact Control.chosen_no _ yes no x A s t (digit.trans h) (by simpa only [h] using both)
        | true=>exact Control.chosen_yes _ yes no x A s t (digit.trans h) (by simpa only [h] using both)
      have complete:=Control.chosen_yes (fun sn : Snap r=>sn.present) inner_ leaf_ x A s t on pick
      refine ⟨t,run_more complete (by omega),?_⟩
      simpa only [extra,List.length_cons,Nat.add_lt_add_iff_right,List.append_assoc,List.singleton_append] using val

end Paper7.CircuitLanguages.Preparation.Exceptions
#print axioms Paper7.CircuitLanguages.Preparation.Exceptions.walks
