import Paper7.WordMultiTapeCounterPairedFiles
import Paper7.WordMultiTapeEmitterKernel
import Paper7.WordMultiTapeCounterRawStream

/-! Count the actual input length, then use its physical countdown to
run one printer after the last input symbol. Suppressing the earlier
printer's output preserves every original head and control step. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall
open Stmt Stmt.Call Stmt.Emitter

def silence : Stmt Z k→Stmt Z k
  | .skip=>.skip | .inc i=>.inc i | .dec i=>.dec i | .emit _=>.skip
  | .seq a b=>.seq (silence a) (silence b) | .cond i a b=>.cond i (silence a) (silence b)
  | .loop i c=>.loop i (silence c)

theorem quiet {c : Stmt Z k} {s t : Store Z k} (run_:Does c s n t) (xs : List Z):
    Does (silence c) (⟨s.reg,xs⟩:Store Z k) n ⟨t.reg,xs⟩:=by
  induction run_ with
  | skip=>exact Does.skip _
  | inc=>exact Does.inc _ _
  | dec=>exact Does.dec _ _
  | emit=>exact Does.skip _
  | seq _ _ a b=>exact Does.seq a b
  | yes h _ a=>exact Does.yes h a
  | no h _ a=>exact Does.no h a
  | stop h=>exact Does.stop h
  | again h _ _ a b=>exact Does.again h a b

def clocks (s n : ℕ) : Fin (s+1)→ℕ:=Fin.lastCases n (fun _=>0)
def width (k s : ℕ):=k+(s+1)+1
def state (registers : Fin k→ℕ) (s n : ℕ) (os : List Z):=pack registers (⟨clocks s n,os⟩:Store Z (s+1))
def timer (k s : ℕ) : Fin (width k s):=child k (Fin.last s)
def incTime (k s : ℕ) : Stmt Z (width k s):=Placement.rename (localBank k (s+1)) (.inc (Fin.last s))
def decTime (k s : ℕ) : Stmt Z (width k s):=Placement.rename (localBank k (s+1)) (.dec (Fin.last s))
def lift (s : ℕ) (c : Stmt Z k):=Placement.rename (parentBank k (s+1)) c

theorem tick (s n v : ℕ) : update (clocks s n) (Fin.last s) v=clocks s v:=by
  funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [clocks,update]

theorem time_is (reg : Fin k→ℕ) (s n : ℕ) (os : List Z):(state reg s n os).reg (timer k s)=n:=by
  simp only [state,timer,at_child,clocks,Fin.lastCases_last]

theorem plus_one (reg : Fin k→ℕ) (s n : ℕ) (os : List Z):Does (incTime k s) (state reg s n os) 1 (state reg s (n+1) os):=by
  have small:=Does.inc (⟨clocks s n,os⟩:Store Z (s+1)) (Fin.last s)
  simp only [clocks,Fin.lastCases_last] at small
  change Does _ _ 1 (⟨update (clocks s n) (Fin.last s) (n+1),os⟩:Store Z (s+1)) at small
  rw [tick] at small
  exact local_run reg small

theorem minus_one (reg : Fin k→ℕ) (s n : ℕ) (os : List Z):Does (decTime k s) (state reg s (n+1) os) 1 (state reg s n os):=by
  have small:=Does.dec (⟨clocks s (n+1),os⟩:Store Z (s+1)) (Fin.last s)
  simp only [clocks,Fin.lastCases_last,Nat.add_one_sub_one] at small
  change Does _ _ 1 (⟨update (clocks s (n+1)) (Fin.last s) n,os⟩:Store Z (s+1)) at small
  rw [tick] at small
  exact local_run reg small

theorem lifted {c : Stmt Z k} {a b : Store Z k} (h : Does c a t b) (s n : ℕ):
    Does (lift s c) (state a.reg s n a.out) t (state b.reg s n b.out):=preserve_child _ h

theorem zero_bank (k s : ℕ) (os : List Z):state (fun _ : Fin k=>0) s 0 os=⟨fun _=>0,os⟩:=by
  have zero:clocks s 0=fun _=>0:=by funext j;refine Fin.lastCases ?_ (fun i=>?_) j <;> simp [clocks]
  unfold state;rw [zero];exact all_zero k (s+1) os

end Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.FinalCall.minus_one
