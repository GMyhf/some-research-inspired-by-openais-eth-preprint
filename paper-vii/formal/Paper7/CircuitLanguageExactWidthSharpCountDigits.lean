import Paper7.CircuitOracleCountIndexField
import Paper7.CircuitLanguageExactWidthSharpDecision

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
open Relativized Counter BinaryCounter WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt

theorem measure_fast (s : Tape) (v w j : ℕ) (out : Word):
    ∃t≤(8*v+9)*(BinaryCounter.width v)+1,Does BinaryCounter.measure (stage s v w j 0 out) t
      (stage s 0 (w+BinaryCounter.width v) j 0 (out++List.replicate (BinaryCounter.width v) true)):=by
  induction v using Nat.strong_induction_on generalizing w out with
  | h v ih=>
    by_cases zero:v=0
    · subst v;exact ⟨1,by simp [BinaryCounter.width],by simpa [BinaryCounter.width,BinaryCounter.measure] using
        (Does.stop (i:=(0:Fin 10)) (a:=widthBody) (s:=stage s 0 w j 0 out) rfl)⟩
    · obtain ⟨t,le,run_⟩:=ih (v/2) (by omega) (w+1) (out++[true])
      have ex:=divFee_le v
      have low:=Nat.mul_le_mul_right (BinaryCounter.width (v/2)) (show 8*(v/2)+9≤8*v+9 by omega)
      have path:=Does.again (show (stage s v w j 0 out).reg 0≠0 from zero) (rising s v w j out) run_
      refine ⟨1+(divFee v+2)+t,?_,?_⟩
      · rw [down v zero,Nat.mul_add,Nat.mul_one];omega
      · have ones:List.replicate (BinaryCounter.width v) true=true::List.replicate (BinaryCounter.width (v/2)) true:=by
          rw [down v zero,Nat.add_comm 1,List.replicate_succ]
        rw [ones,down v zero];simpa [BinaryCounter.measure,List.append_assoc,Nat.add_assoc] using path

def numberFee (n w : ℕ):=10+(7*n+2)+((8*n+9)*w+1)+(1+digitFee n w)*w+2
theorem numeral_fast (s : Tape) (out : Word):
    ∃t≤numberFee (s.reg 6) (Fields.width (s.reg 6)),Does numeral (stage s 0 0 0 0 out) t
      (stage s 0 0 0 0 (out++Fields.natField (s.reg 6))):=by
  let n:=s.reg 6
  by_cases zero:n=0
  · have z:s.reg 6=0:=zero
    have h:=print_literal (Fields.natField 0) (stage s 0 0 0 0 out)
    rw [z];refine ⟨_,?_,Does.yes (show (stage s 0 0 0 0 out).reg 6=0 from zero) h⟩;decide
  · let w:=Fields.width n;have len:BinaryCounter.width n=w:=if_neg zero
    obtain ⟨t,lt,meas⟩:=measure_fast s n 0 0 out
    rw [len,Nat.zero_add] at meas;rw [len] at lt
    let h:=out++List.replicate w true
    have sep:Does (.emit false) (stage s 0 w 0 0 h) 1 (stage s 0 w 0 0 (h++[false])):=Does.emit ..
    obtain ⟨u,lu,digits⟩:=emitted_all s w (h++[false])
    rw [show s.reg 6=n from rfl] at lu
    rw [show s.reg 6=n from rfl,field _ _ (Fields.width_pos n)] at digits
    have data:(h++[false])++CircuitEncoding.Code.field w n=out++Fields.natField n:=by simp [h,w,Fields.natField,Fields.unary,List.append_assoc]
    rw [data] at digits
    have path:=Does.no (i:=(6:Fin 10)) (a:=literal (Fields.natField 0)) (show (stage s 0 0 0 0 out).reg 6≠0 from zero)
      (Does.seq (fetched s out) (Does.seq meas (Does.seq sep digits)))
    refine ⟨_,?_,path⟩
    change 1+(7*n+2+(t+(1+u)))≤numberFee n w
    unfold numberFee;omega

theorem numeral_budget (n b : ℕ):numberFee n b≤100*(n+1)*(b+1)^2:=by
  unfold numberFee digitFee;ring_nf;omega

theorem digit_bound (n w : ℕ) (small:n≤2^w):Fields.width n≤w+1:=by
  unfold Fields.width;apply Nat.add_le_add_right
  by_contra bad
  have pos:n≠0:=by intro eq;subst n;simp at bad
  have power:2^(w+1)≤n:=(Nat.le_log2 pos).mp (by omega)
  rw [Nat.pow_succ] at power;have nonzero:=Nat.two_pow_pos w;omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.numeral_fast
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Sharp.numeral_budget

