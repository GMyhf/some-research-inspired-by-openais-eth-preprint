import Paper7.NormalBarrierSparseWalshCICondenserField
import Paper7.NormalBarrierBinaryModulusTrace

/-! Binary exponentiation of seed-field words. The certificate counts
at most two actual modular multiplications per exponent bit; each
multiplication has an already verified linear count of shifts and
packed binary additions. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Condenser
open QuadraticVerifier BinaryModulus QuotientRecovery.BinaryBasis

def powerBits (g v : Row (d+1)) : ℕ→ℕ→Row (d+1)×ℕ
  | 0,_=>(oneWord _,0)
  | l+1,e=>
    let r:=powerBits g v l (e/2)
    let square:=multiply g r.1 r.1
    if e%2=0 then (square.1,r.2+1) else ((multiply g square.1 v).1,r.2+2)

theorem powerBits_exact (g v : Row (d+1)) (l e : ℕ) (fits : e<2^l) :
    decode g (powerBits g v l e).1=(decode g v)^e ∧ (powerBits g v l e).2≤2*l := by
  induction l generalizing e with
  | zero=>
    have z : e=0:=by simpa using fits
    simp [powerBits,z,decode,one_word]
  | succ l ih=>
    have short : e/2<2^l:=by rw [pow_succ] at fits;omega
    obtain ⟨eq,cost⟩:=ih _ short
    let r:=powerBits g v l (e/2)
    have sq:= (multiply_exact g r.1 r.1).1
    change decode g r.1=(decode g v)^(e/2) at eq
    rw [eq,←pow_add] at sq
    by_cases even:e%2=0
    · change decode g (if e%2=0 then ((multiply g r.1 r.1).1,r.2+1) else ((multiply g (multiply g r.1 r.1).1 v).1,r.2+2)).1=_ ∧ _
      rw [if_pos even];constructor
      · exact sq.trans (congrArg (fun n=>(decode g v)^n) (by omega))
      · simp only [powerBits,if_pos even];omega
    · have extra:=(multiply_exact g (multiply g r.1 r.1).1 v).1
      rw [sq,←pow_succ] at extra
      constructor
      · simp only [powerBits,if_neg even]
        exact extra.trans (congrArg (fun n=>(decode g v)^n) (by omega))
      · simp only [powerBits,if_neg even];omega

theorem exponent_bits (i : Fin w) (j : Fin m) (b : ℕ) :
    i.val*(2^b)^j.val<2^(w+b*m+1) := by
  have wbound : i.val<2^w:=i.isLt.trans_le (Nat.le_of_lt ((Nat.lt_two_pow_self : w<2^w)))
  have power : (2^b)^j.val≤2^(b*m) := by
    rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b j.isLt.le)
  have result_:=Nat.mul_le_mul wbound.le power
  rw [←pow_add] at result_
  rw [pow_succ]
  have := Nat.two_pow_pos (w+b*m);omega

def columnWord (g a v : Row (d+1)) (n b m : ℕ) (i : Fin w) (j : Fin m) :=
  let e:=i.val*(2^b)^j.val
  let bits:=w+b*m+1
  let A:=powerBits g a bits (e/n)
  let V:=powerBits g v bits (e%n)
  ((multiply g A.1 V.1).1,A.2+V.2+1)

theorem columnWord_exact (g a v : Row (d+1)) (n b m : ℕ) (i : Fin w) (j : Fin m) :
    let e:=i.val*(2^b)^j.val
    decode g (columnWord g a v n b m i j).1=(decode g a)^(e/n)*(decode g v)^(e%n) ∧
    (columnWord g a v n b m i j).2≤4*(w+b*m+1)+1 := by
  let e:=i.val*(2^b)^j.val
  let L:=w+b*m+1
  obtain ⟨qa,qc⟩:=powerBits_exact g a L (e/n) ((Nat.div_le_self ..).trans_lt (exponent_bits i j b))
  obtain ⟨ra,rc⟩:=powerBits_exact g v L (e%n) ((Nat.mod_le ..).trans_lt (exponent_bits i j b))
  exact ⟨(multiply_exact ..).1.trans (congrArg₂ (·*·) qa ra),by change (powerBits g a L (e/n)).2+(powerBits g v L (e%n)).2+1≤4*L+1;omega⟩

end Paper7.NormalBarrier.SparseWalshCI.Condenser
#print axioms Paper7.NormalBarrier.SparseWalshCI.Condenser.columnWord_exact
