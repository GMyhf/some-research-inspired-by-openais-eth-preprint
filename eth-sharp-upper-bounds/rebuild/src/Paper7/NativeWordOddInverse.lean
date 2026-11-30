import Paper7.NativeWordNewtonSeed

namespace Paper7.NativeWordNewton
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem inverse_identity (w d:ℕ) (odd_:Odd d):
    (d:Word w)*WordSimulation.newtonValue (d:Word w) w=1:=by
  obtain ⟨s,hs⟩:=odd_
  have repr:=congrArg (fun n:ℕ=>(n:Word w)) hs
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at repr
  have factor:1-(d:Word w)=2*(-(s:Word w)):=by rw [repr];ring
  have nil:(2:Word w)^w=0:=by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
  have longer:(2:Word w)^(2^w)=0:=pow_eq_zero_of_le (Nat.le_of_lt (Nat.lt_two_pow_self)) nil
  have residual:=WordSimulation.newton_residual (d:Word w) w
  rw [factor,mul_pow,longer,zero_mul] at residual
  exact (sub_eq_zero.mp residual).symm

theorem inverse_value (w d:ℕ) (odd_:Odd d):
    WordSimulation.newtonValue (d:Word w) w=Ring.inverse (d:Word w):=by
  have one:=inverse_identity w d odd_
  have unit:IsUnit (d:Word w):=isUnit_of_mul_eq_one _ _ one
  exact unit.mul_left_cancel (one.trans (Ring.mul_inverse_cancel _ unit).symm)

def program (w u d:Term h):Family h:=
  .seq (prepare w d) (loop w u (accumulator w d) (twoAt w d) (oneAt w d) d (work w d) w)

theorem inverted (w u d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (D:ℕ) (odd_:Odd D)
    (fit:u.eval v+w.eval v≤d.eval v)
    (raw:view m (u.eval v) (w.eval v)=BitStream.low (w.eval v) D []):
    let out:=rows 0 m ((program w u d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      view out ((accumulator w d).eval v) (w.eval v)=encode (w.eval v) (Ring.inverse (D:Word (w.eval v))):=by
  let start:=rows 0 m ((prepare w d).rows v)
  have ov:(oneAt w d).eval v=d.eval v+w.eval v:=rfl
  have tv:(twoAt w d).eval v=d.eval v+2*w.eval v:=by simp only [twoAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have av:(accumulator w d).eval v=d.eval v+3*w.eval v:=by simp only [accumulator,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have dv:(work w d).eval v=d.eval v+4*w.eval v:=by simp only [work,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have seed:=initialized w d v m
  have input:view start (u.eval v) (w.eval v)=encode (w.eval v) (D:Word (w.eval v)):=by
    rw [encode_cast]
    exact (below_view m start (d.eval v) _ _ seed.1 fit).trans raw
  have run_:=iterated w u (accumulator w d) (twoAt w d) (oneAt w d) d (work w d) w v start (D:Word (w.eval v))
    (by omega) (by omega) (by omega) (by omega) (by omega) input seed.2.2.2.2 seed.2.2.2.1 seed.2.2.1 seed.2.1
    (w.eval v) le_rfl
  rw [inverse_value _ _ odd_] at run_
  simp only [program,Family.rows,rows_append]
  exact ⟨fun i hi=>(run_.1 i (by omega)).trans (seed.1 i hi),run_.2⟩

end Paper7.NativeWordNewton
#print axioms Paper7.NativeWordNewton.inverted
