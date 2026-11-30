import ClauseCertifiedB
import BinarySparseCodeBounds

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl.Files
open Paper7.NativePublicNumbers (logarithm_from quotient_from)
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open ETHSharpOuter.BinaryCodeParams
open ETHSharpOuter.BinaryLocal (localCount localCut localDenom)

theorem dimension_quotient (m D : Nat) (hm : 0<m) (hd : 0<D) :
    dimensionFor m D = Nat.clog 2 ((m-1)/D+1) := by
  have iff_ (j : Nat) : (m-1)/D+1≤2^j ↔ m≤D*2^j := by
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul hd, Nat.mul_comm (2^j) D]
    omega
  apply Nat.le_antisymm
  · apply dimensionFor_le m hd
    apply (iff_ _).mp
    exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp le_rfl
  · apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
    exact (iff_ _).mpr (dimensionFor_spec m hd)

private theorem binaryTerm {α : Type} (src : α→Word) (a b : α→Nat)
    (A : Prints src (fun x=>tally (a x))) (B : Prints src (fun x=>tally (b x)))
    (T : Term 2) : Prints src (fun x=>tally (T.eval (![a x,b x]))) := by
  apply term src (by decide : 2≤252) (fun x=>![a x,b x]) _ T
  intro i
  fin_cases i
  · exact A
  · exact B

private theorem product {α : Type} (src : α→Word) (a b : α→Nat)
    (A : Prints src (fun x=>tally (a x))) (B : Prints src (fun x=>tally (b x))) :
    Prints src (fun x=>tally (a x*b x)) := by
  apply (binaryTerm src a b A B ((Term.var 0 : Term 2).times (.var 1))).congr
  intro x
  rw [Term.times_value]
  rfl

private theorem minimum {α : Type} (src : α→Word) (a b : α→Nat)
    (A : Prints src (fun x=>tally (a x))) (B : Prints src (fun x=>tally (b x))) :
    Prints src (fun x=>tally (min (a x) (b x))) := by
  apply (binaryTerm src a b A B ((Term.var 0 : Term 2).minus ((Term.var 0 : Term 2).minus (.var 1)))).congr
  intro x
  apply congrArg tally
  change a x-(a x-b x)=min (a x) (b x)
  omega

private theorem predTally {α : Type} (src : α→Word) (a : α→Nat)
    (A : Prints src (fun x=>tally (a x))) :
    Prints src (fun x=>tally (a x-1)) :=
  (binaryTerm src a (fun _=>1) A (constant src (tally 1)) ((Term.var 0 : Term 2).minus (.var 1)))

def tannerMetadata (m B : Nat) : Word :=
  pair (tally (gapDenom m B))
    (pair (tally (degree m B)) (pair (tally (dimension m B))
      (pair (tally (localRows m B)) (tally (localCut (degree m B) B (logSize m))))))

set_option maxHeartbeats 1600000 in
/-- All parameters are reconstructed from actual measured positive m and B.
In particular, the two search tables are not required as input. -/
theorem actual_tanner_metadata {α : Type} (src : α→Word) (m B : α→Nat)
    (hm : ∀ x,0<m x) (hB : ∀ x,0<B x)
    (M : Prints src (fun x=>tally (m x))) (Cap : Prints src (fun x=>tally (B x))) :
    Prints src (fun x=>tannerMetadata (m x) (B x)) := by
  let L (x : α) := logSize (m x)
  have Lp : Prints src (fun x=>tally (L x)) := by
    apply (logarithm_from src (fun x=>m x+1) (fun _=>Nat.succ_pos _) M.successor).congr
    intro x
    exact congrArg tally (clog_succ_eq_log_add (m x) (hm x))
  let G (x : α) := gapDenom (m x) (B x)
  let gProd := product src (fun _=>200) B (constant src (tally 200)) Cap
  have Gp : Prints src (fun x=>tally (G x)) := product src _ _ gProd Lp
  have Gsq := product src G G Gp Gp
  have eightG := product src (fun _=>8) (fun x=>G x*G x) (constant src (tally 8)) Gsq
  have Dub : Prints src (fun x=>tally (degreeBound (m x) (B x))) := by
    apply (product src _ _ eightG Lp).congr
    intro x
    simp only [degreeBound,pow_two,G,L]
  let D (x : α) := degree (m x) (B x)
  have Dp : Prints src (fun x=>tally (D x)) := minimum src _ _ M Dub
  have dp (x : α) : 0<D x := degree_pos (hm x) (hB x)
  let ceil (x : α) := (m x-1)/D x+1
  have ceilp : Prints src (fun x=>tally (ceil x)) :=
    (quotient_from src (fun x=>m x-1) D dp (predTally src m M) Dp).successor
  have r : Prints src (fun x=>tally (dimension (m x) (B x))) := by
    apply (logarithm_from src ceil (fun _=>Nat.succ_pos _) ceilp).congr
    intro x
    exact congrArg tally (dimension_quotient (m x) (D x) (hm x) (dp x)).symm
  have bin := product src (fun _=>8) B (constant src (tally 8)) Cap
  have rows : Prints src (fun x=>tally (localRows (m x) (B x))) :=
    (quotient_from src (fun x=>D x-1) (fun x=>8*B x)
      (fun x=>Nat.mul_pos (by decide) (hB x)) (predTally src D Dp) bin).successor
  let cutD (x : α) := localDenom (B x) (L x)
  have cutDp : Prints src (fun x=>tally (cutD x)) :=
    product src _ _ (product src (fun _=>100) B (constant src (tally 100)) Cap) Lp
  have cutpos (x : α) : 0<cutD x := by
    have b := hB x
    have l := logSize_pos (m x)
    unfold cutD localDenom L
    positivity
  have cut : Prints src (fun x=>tally (localCut (D x) (B x) (L x))) :=
    (quotient_from src (fun x=>D x-1) cutD cutpos (predTally src D Dp) cutDp).successor
  exact Gp.both (Dp.both (r.both (rows.both cut)))

#print axioms dimension_quotient
#print axioms actual_tanner_metadata
end SharpETH.GeneralSender.ClauseBank


