import Paper7.FinitePrecisionAddressWriter

/-! Fixed-width multiplication on two sequential binary tapes. Every
multiplier bit triggers two measured ripples, including its zero case. -/

namespace Paper7.BitStream

structure ProductRun where
  tape : Tape
  columns : ℕ
  tests : ℕ

def times (w:ℕ) : ℕ→Tape→Tape→ProductRun
  | 0,_,_=>⟨low w 0 [],0,0⟩
  | k+1,a,b=>
    let r:=times w k a (tailBits b)
    let d:=runRipple w r.tape r.tape false []
    let x:=if headBit b then a else low w 0 []
    let v:=runRipple w d.tape x false []
    ⟨v.tape,r.columns+d.writes+v.writes,r.tests+1⟩

theorem times_low (w k a b:ℕ) (hb:b<2^k) :
    times w k (low w a []) (low k b [])=⟨low w (a*b) [],2*w*k,k⟩ := by
  induction k generalizing b with
  | zero=>
    have z:b=0:=by simpa using hb
    simp [z,times]
  | succ k ih=>
    have half:b/2<2^k:=(Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hb)
    change (let r:=times w k (low w a []) (low k (b/2) [])
            let d:=runRipple w r.tape r.tape false []
            let x:=if decide (b%2=1) then low w a [] else low w 0 []
            let v:=runRipple w d.tape x false []
            ProductRun.mk v.tape (r.columns+d.writes+v.writes) (r.tests+1))=_
    rw [ih _ half];dsimp only
    simp only [indexed_add,digit,Bool.false_eq_true,if_false,Nat.add_zero]
    by_cases odd:b%2=1
    · simp only [decide_eq_true odd,if_true,indexed_add,digit,Bool.false_eq_true,if_false,Nat.add_zero]
      have h:b=b/2+b/2+1:=by omega
      rw [show a*(b/2)+a*(b/2)+a=a*b by calc
        _=a*(b/2+b/2+1):=by ring
        _=a*b:=congrArg (a*·) h.symm]
      congr 1;ring
    · simp only [decide_eq_false odd,if_false,indexed_add,digit,Bool.false_eq_true,Nat.add_zero]
      have h:b=b/2+b/2:=by omega
      rw [show a*(b/2)+a*(b/2)=a*b by rw [←Nat.mul_add];exact congrArg _ h.symm]
      congr 1;ring

#print axioms times_low
end Paper7.BitStream
