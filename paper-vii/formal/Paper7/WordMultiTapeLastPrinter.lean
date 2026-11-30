import Paper7.WordMultiTapeLastCounter

/-! A final public printer reads selected registers of the original
parser after the countdown's last decrement. Its scratch and output
use the same physical bank throughout the two scans. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall
open Stmt Stmt.Call Stmt.Emitter

def window (k s : ℕ) : Space (width k s) s:=⟨k,by unfold width;omega⟩
def chosen (s : ℕ) (p : Fin d→Fin k) : Fin d→Fin (width k s):=fun i=>parent (s+1) (p i)
def first (f : X→Stmt Z k) (s : ℕ) (x : X) : Stmt Z (width k s):=.seq (lift s (f x)) (incTime k s)
def second (g : X→Stmt Z k) (P : Printer Z d) (p : Fin d→Fin k) (x : X) : Stmt Z (width k P.scratch):=
  .seq (lift P.scratch (silence (g x))) (.seq (decTime k P.scratch)
    (.cond (timer k P.scratch) (P.stmt (chosen P.scratch p) (window k P.scratch)) .skip))

theorem window_clear (reg : Fin k→ℕ) (s n : ℕ) (os : List Z):Clear (state reg s n os) (window k s):=by
  intro i
  have slot:(window k s).slot i=child k i.castSucc:=Fin.ext rfl
  rw [slot]
  simp only [state,at_child,clocks,Fin.lastCases_castSucc]

theorem chosen_value (reg : Fin k→ℕ) (s n : ℕ) (os : List Z) (p : Fin d→Fin k):
    (state reg s n os).reg ∘ chosen s p=reg ∘ p:=by
  funext i
  exact at_parent _ _ _

theorem count_step {f : X→Stmt Z k} (h : Does (f x) a u b) (s n : ℕ):
    Does (first f s x) (state a.reg s n a.out) (u+1) (state b.reg s (n+1) b.out):=
  Does.seq (lifted h s n) (plus_one _ _ _ _)

theorem inner_step {g : X→Stmt Z k} (h : Does (g x) a u b) (P : Printer Z d) (p : Fin d→Fin k) (n : ℕ) (os : List Z):
    Does (second g P p x) (state a.reg P.scratch (n+1+1) os) (u+3) (state b.reg P.scratch (n+1) os):=by
  have ne:(state b.reg P.scratch (n+1) os).reg (timer k P.scratch)≠0:=by rw [time_is];omega
  exact Does.seq (lifted (quiet h os) P.scratch (n+1+1)) (Does.seq (minus_one b.reg P.scratch (n+1) os) (Does.no ne (Does.skip _)))

theorem final_step {g : X→Stmt Z k} (h : Does (g x) a u b) (P : Printer Z d) (p : Fin d→Fin k) (os : List Z)
    (limit : ∀i,b.reg (p i)≤N):
    ∃v,v≤P.fee.eval N ∧ Does (second g P p x) (state a.reg P.scratch 1 os) (u+(1+(1+v)))
      (state b.reg P.scratch 0 (os++P.text (b.reg ∘ p))):=by
  let c:=state b.reg P.scratch 0 os
  have outs:Before (chosen P.scratch p) (window k P.scratch):=fun i=>(p i).isLt
  have bounded:Limited c (chosen P.scratch p) N:=by
    intro i
    change ((state b.reg P.scratch 0 os).reg ∘ chosen P.scratch p) i≤N
    rw [chosen_value]
    exact limit i
  obtain ⟨v,cost,ran⟩:=P.run (chosen P.scratch p) (window k P.scratch) c N outs (window_clear b.reg P.scratch 0 os) bounded
  dsimp only [c] at ran
  rw [chosen_value] at ran
  exact ⟨v,cost,Does.seq (lifted (quiet h os) _ _) (Does.seq (minus_one _ _ _ _) (Does.yes (time_is ..) ran))⟩

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall.final_step
