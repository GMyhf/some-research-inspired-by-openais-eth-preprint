import Paper7.FinitePrecisionAddressWriter
import Paper7.UniversalOutput

/-! A sequential binary reader for the equality tests in the universal
row generator. Public gate numbers are expanded once, least-significant
bit first, reversed, and consumed in the verifier's prescribed order. -/

namespace Paper7.UniversalGenerator
open UniversalCodec UniversalRow BooleanExpressions BitStream
variable {I:Type}

theorem low_list (q z:ℕ) : low q z []=List.ofFn (fun j:Fin q=>z.testBit j.val) := by
  induction q generalizing z with
  | zero=>rfl
  | succ q ih=>rw [low,List.ofFn_succ,ih];simp [Nat.testBit_succ]

theorem digits_bit (q z:ℕ) (hz:z<2^q) (i:Fin q) :
    FiniteThreshold.digits q z i=z.testBit (q-1-i.val) := by
  induction q generalizing z with
  | zero=>exact i.elim0
  | succ q ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [FiniteThreshold.digits,Fin.cases_zero,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h:z/2^q<2:=(Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ,Nat.mul_comm] using hz)
      rw [Nat.mod_eq_of_lt h]
      by_cases p:2^q≤z
      · have a:1≤z/2^q:=(Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using p)
        simp [p,show z/2^q=1 by omega]
      · simp [p,Nat.div_eq_of_lt (by omega: z<2^q)]
    · change FiniteThreshold.digits q (z%2^q) j=_
      rw [ih _ (Nat.mod_lt _ (by positivity)),Nat.testBit_mod_two_pow]
      have h:q-1-j.val<q:=by have:=j.isLt;omega
      rw [show decide (q-1-j.val<q)=true by exact decide_eq_true h,Bool.true_and]
      congr 1
      simp [Fin.val_succ,show q-1-j.val=q-(j.val+1) by omega]

theorem big_list (q z:ℕ) (hz:z<2^q) :
    (low q z []).reverse=List.ofFn (FiniteThreshold.digits q z) := by
  rw [low_list]
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_reverse,List.length_ofFn,List.getElem_ofFn]
    rw [digits_bit _ _ hz]

def literal (id:I) (b:Bool) : Expr I:=if b then .input id else .not (.input id)

def readTest : (q:ℕ)→(Fin q→I)→Tape→Expr I×ℕ
  | 0,_,_ =>(.constant true,0)
  | q+1,id,bs=>
    let tail:=readTest q (fun a=>id a.succ) (tailBits bs)
    (.and (literal (id 0) (headBit bs)) tail.1,tail.2+1)

theorem readTest_spec (q:ℕ) (id:Fin q→I) (d:Fin q→Bool) :
    readTest q id (List.ofFn d)=(UniversalRow.test q id d,q) := by
  induction q with
  | zero=>rfl
  | succ q ih=>
    rw [List.ofFn_succ,readTest,tailBits,headBit,ih]
    simp only [UniversalRow.test,List.ofFn_succ,all,literal]

def numericTest (q:ℕ) (id:Fin q→I) (z:ℕ) : Expr I×ℕ :=
  readTest q id (low q z []).reverse

theorem numericTest_spec (q:ℕ) (id:Fin q→I) (z:ℕ) (hz:z<2^q) :
    numericTest q id z=(UniversalRow.test q id (FiniteThreshold.digits q z),q) := by
  rw [numericTest,big_list _ _ hz,readTest_spec]

#print axioms numericTest_spec
end Paper7.UniversalGenerator
