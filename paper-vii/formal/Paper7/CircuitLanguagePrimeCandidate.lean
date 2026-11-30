import Paper7.CircuitLanguageSparseRecord
import Paper7.CircuitLanguagePrimeTrial
import Paper7.CircuitLanguageCounterTransfers

/-! Load the current candidate from the outer loop, execute its full
trial division, store its Boolean decision and clear the local bank
before the next use. All other live data is preserved. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open Relativized Counter ReductionLanguages WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

def unloadOps : List (Transfer.Op 18):=[.move 1 17,.clear 5]
def test : Stmt Bool 18:=(copyAdd 15 5 4).seq
  ((Placement.rename (layout (by decide : 8≤18)) PrimeTrial.actual).seq (Transfer.code unloadOps))
def trialFee (p : ℕ) := 7*p+2+(100*(p+1)^3+(5+(2*p+1)))

theorem execute_trial (n d q p : ℕ) (out : Word) (two : 2≤p) :
    ∃t≤trialFee p,Does test (top (params n d q p 0 0) out) t
      (top (params n d q p 0 (Sparse.trial p).toNat) out) := by
  let g:=params n d q p 0 0
  let s:=top g out
  let f:=fun b=>host (by decide : 8≤18) g (PrimeTrial.bank 0 b 0 0 p 0 0 out)
  let v:=(Sparse.trial p).toNat
  have cp:=copied s (15:Fin 18) 5 4 (by decide) (by decide) (by decide) rfl
  have load_ : s.set 5 (s.reg 5+s.reg 15)=f 0:=by
    ext j
    · fin_cases j <;>simp +decide [s,g,f,top,params,host,layout,PrimeTrial.bank,Placement.fill,
        WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [load_] at cp
  obtain ⟨u,hu,run⟩:=PrimeTrial.trial p out two
  have checked:=Placement.exact run (layout (by decide : 8≤18)) s.reg
  change Does _ (f 0) u (f v) at checked
  have clear_:=Transfer.executes unloadOps (f v) (by trivial)
  have reached : Transfer.output unloadOps (f v)=top (params n d q p 0 v) out := by
    ext j
    · fin_cases j <;>simp +decide [unloadOps,Transfer.output,Transfer.Op.after,f,host,top,g,params,layout,
        PrimeTrial.bank,Placement.fill,WordSimulation.MultiTape.Placement.Layout.prefix,Store.set,update]
    · rfl
  rw [reached] at clear_
  have time : Transfer.cost unloadOps (f v)=3*v+1+(2*p+1+1):=by rfl
  rw [time] at clear_
  refine ⟨_,?_,Does.seq cp (Does.seq checked clear_)⟩
  change 7*p+2+(u+(3*v+1+(2*p+1+1)))≤trialFee p
  unfold trialFee
  have small : v≤1:=Bool.toNat_le _
  omega

def nextOps : List (Transfer.Op 18):=[.inc 15,.clear 17]
def yesOps : List (Transfer.Op 18):=[.inc 15,.dec 14,.clear 16]
theorem skip_candidate (n d q p : ℕ) (out : Word) : Does (Transfer.code nextOps)
    (top (params n d q p 0 0) out) 3 (top (params n d q (p+1) 0 0) out) := by
  let s:=top (params n d q p 0 0) out
  have run:=Transfer.executes nextOps s (by trivial)
  have eq : Transfer.output nextOps s=top (params n d q (p+1) 0 0) out:=by
    ext j
    · fin_cases j <;>rfl
    · rfl
  rw [eq] at run;exact run

theorem accept_candidate (n d q p r : ℕ) (out : Word) : Does (Transfer.code yesOps)
    (top (params n d q p r 0) out) (1+(1+(2*r+1+1))) (top (params n d (q-1) (p+1) 0 0) out) := by
  let s:=top (params n d q p r 0) out
  have run:=Transfer.executes yesOps s (by trivial)
  have eq : Transfer.output yesOps s=top (params n d (q-1) (p+1) 0 0) out:=by
    ext j
    · fin_cases j <;>rfl
    · rfl
  rw [eq] at run;exact run
end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.execute_trial
