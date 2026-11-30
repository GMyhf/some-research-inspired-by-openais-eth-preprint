import Paper7.CircuitLanguagePrimeInput
import Paper7.CircuitLanguagePrimeCandidate

/-! A complete physical candidate iteration. Composite candidates
advance without emitting a record. A prime causes a fresh original-
input pass and one fully serialized input-specific inquiry. -/
namespace Paper7.CircuitLanguages.Preparation.PrimeStream
open Relativized Counter ReductionLanguages

def keep := (scanInput.thenDo (.arith record)).thenDo (.arith (Transfer.code yesOps))
def discard : Piece 18 := .arith (Transfer.code nextOps)
def choose := Control.choose (fun s : Snap 18=>s.zero 17) discard keep
def round_ := (Piece.arith test).thenDo choose
def bytes (x : Input) (d p : ℕ) := Scratch.Map.record
  (Sparse.Question.mk d x.1 p (Sparse.scan p x.1 x.2 0)).write
def added (x : Input) (d p : ℕ) := if Sparse.trial p then bytes x d p else []
def roundFee (B : ℕ):=trialFee B+scanFee B B+lengthFee B+3*numberFee B+2*B+20

theorem round_run (x : Input) (d q p B : ℕ) (out : Word) (A : Word→Bool)
    (two : 2≤p) (hn : x.1≤B) (hd : d≤B) (hp : p≤B) :
    Runs round_ x A (hold x.1 d q p 0 0 out 0)
      (hold x.1 d (q-(Sparse.trial p).toNat) (p+1) 0 0 (out++added x d p) 0) (roundFee B) := by
  let n:=x.1
  let v:=Sparse.scan p n x.2 0
  have pos:0<p:=by omega
  have rlt:v<p:=by rw [show v=(0*2^n+FiniteThreshold.number x.2)%p from Sparse.scan_value p pos n x.2 0 pos];exact Nat.mod_lt _ pos
  obtain ⟨t,le,tst⟩:=execute_trial n d q p out two
  have tested:=run_more (run_arith x A 0 tst) le
  have tq : trialFee p≤trialFee B:=by unfold trialFee;gcongr
  cases h:Sparse.trial p with
  | false=>
    rw [h] at tested
    let a:=hold n d q p 0 0 out 0
    have path:=run_arith x A 0 (skip_candidate n d q p out)
    have chosen:=Control.chosen_yes (fun s : Snap 18=>s.zero 17) discard keep x A a _ (by rfl) path
    simp only [added,h,Bool.false_eq_true,if_false,Bool.toNat_false,Nat.sub_zero,List.append_nil]
    exact run_more (run_join tested chosen) (by unfold roundFee;omega)
  | true=>
    rw [h] at tested
    let g:=params n d q p v 0
    have input_:=input_run x d q p out A pos
    obtain ⟨u,lu,print_⟩:=rendered g out
    have field:=run_more (run_arith x A 0 print_) lu
    have done_:=run_arith x A 0 (accept_candidate n d q p v (out++packet g))
    let s:=hold n d q p 0 1 out 0
    have chosen:=Control.chosen_no (fun sn : Snap 18=>sn.zero 17) discard keep x A s _ (by rfl) (run_join (run_join input_ field) done_)
    simp only [added,h,if_true,Bool.toNat_true]
    refine run_more (run_join tested chosen) ?_
    have sc : scanFee n p≤scanFee B B:=by unfold scanFee ResidueScan.fee;gcongr
    have uh : lengthFee d≤lengthFee B:=by unfold lengthFee;omega
    have nm : Monotone numberFee:=by intro a b le;unfold numberFee;gcongr;exact ResidueDigits.monotone le
    have a:=nm hn
    have b:=nm hp
    have c:=nm (rlt.le.trans hp)
    change trialFee p+1+(1+(scanFee n p+1+(lengthFee d+(numberFee n+(numberFee p+(numberFee v+1))))+1+(1+(1+(2*v+1+1)))))≤roundFee B
    unfold roundFee
    dsimp only [n] at *;omega
end Paper7.CircuitLanguages.Preparation.PrimeStream
#print axioms Paper7.CircuitLanguages.Preparation.PrimeStream.round_run
