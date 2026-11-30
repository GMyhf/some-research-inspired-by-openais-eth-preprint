import Paper7.NativePublicDivision

namespace Paper7.NativeDivisorTest
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def zeroAt (w dst:Term h):Term h:=NativePublicDivision.valueAt w dst
def dividesAt (w dst:Term h):Term h:=NativePublicDivision.flagAt w dst
def equalsAt (w dst:Term h):Term h:=(dividesAt w dst).plus (.constant 2)
def resultAt (w dst:Term h):Term h:=(equalsAt w dst).plus (.constant 2)
def program (w r n dst:Term h):Family h:=
  .seq (NativePublicDivision.program w r n dst)
    (.seq (zeroTemplate w (zeroAt w dst))
      (.seq (equalTemplate w (NativePublicDivision.resultAt w dst) (zeroAt w dst) (dividesAt w dst))
        (.seq (equalTemplate w n dst (equalsAt w dst))
          (gateTemplate (dividesAt w dst) (equalsAt w dst) (resultAt w dst) (fun a b=>!a || b)))))

theorem tested (w r n dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (N:ℕ)
    (positive:0<w.eval v) (rp:0<r.eval v) (rf:r.eval v<2^w.eval v)
    (nfit:N<2^w.eval v) (nf:n.eval v+w.eval v≤dst.eval v)
    (nn:view m (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []):
    let out:=rows 0 m ((program w r n dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      out ((resultAt w dst).eval v)=decide (r.eval v∣N → N=r.eval v):=by
  have later:=NativePublicDivision.result_later w dst v
  have zv:(zeroAt w dst).eval v=(NativePublicDivision.resultAt w dst).eval v+w.eval v:=rfl
  have dv:(dividesAt w dst).eval v=(zeroAt w dst).eval v+w.eval v:=rfl
  have ev:(equalsAt w dst).eval v=(dividesAt w dst).eval v+2:=rfl
  have ov:(resultAt w dst).eval v=(equalsAt w dst).eval v+2:=rfl
  let s:=rows 0 m ((NativePublicDivision.program w r n dst).rows v)
  let t:=rows 0 s (zeroRows (w.eval v) ((zeroAt w dst).eval v))
  let u:=rows 0 t ((equalTemplate w (NativePublicDivision.resultAt w dst) (zeroAt w dst) (dividesAt w dst)).rows v)
  let z:=rows 0 u ((equalTemplate w n dst (equalsAt w dst)).rows v)
  have division:=NativePublicDivision.computed w r n dst v m N positive rp rf nfit nf nn
  have oldt:∀i:ℕ,i<(zeroAt w dst).eval v → t i=s i:=map_old _ _ _ _ _ s
  have rem:view t ((NativePublicDivision.resultAt w dst).eval v) (w.eval v)=BitStream.low (w.eval v) (N%r.eval v) []:=
    (below_view s t ((zeroAt w dst).eval v) _ _ oldt (by rw [zv])).trans division.2.1
  have dvd:=NativeWordEquality.compared w (NativePublicDivision.resultAt w dst) (zeroAt w dst) (dividesAt w dst)
    v t (N%r.eval v) 0 (by omega) (by rw [dv]) ((Nat.mod_lt N rp).trans rf)
    (Nat.two_pow_pos _) rem (zero_value _ _ s)
  have oldu:∀i:ℕ,i<dst.eval v → u i=m i:=fun i hi=>(dvd.1 i (by omega)).trans
    ((oldt i (by omega)).trans (division.1 i hi))
  have nnow:view u (n.eval v) (w.eval v)=BitStream.low (w.eval v) N []:=
    (below_view m u (dst.eval v) _ _ oldu nf).trans nn
  have rnow:view u (dst.eval v) (w.eval v)=BitStream.low (w.eval v) (r.eval v) []:=
    ((below_view t u ((dividesAt w dst).eval v) _ _ dvd.1 (by omega)).trans
      (below_view s t ((zeroAt w dst).eval v) _ _ oldt (by omega))).trans division.2.2
  have eq_:=NativeWordEquality.compared w n dst (equalsAt w dst) v u N (r.eval v)
    (by omega) (by omega) nfit rf nnow rnow
  have dvdNow:z ((dividesAt w dst).eval v)=decide (N%r.eval v=0):=
    (eq_.1 _ (by omega)).trans dvd.2
  have eqNow:z ((equalsAt w dst).eval v)=decide (N=r.eval v):=eq_.2
  simp only [program,Family.rows,rows_append,zero_template,gateTemplate,rows]
  constructor
  · intro i hi
    change writeRow 0 z (gate ((dividesAt w dst).eval v) ((equalsAt w dst).eval v)
      ((resultAt w dst).eval v) (fun a b=>!a || b)) i=m i
    rw [gate_value,if_neg (by omega:(i:ℤ)≠(resultAt w dst).eval v)]
    exact (eq_.1 i (by omega)).trans (oldu i hi)
  · change writeRow 0 z (gate ((dividesAt w dst).eval v) ((equalsAt w dst).eval v)
      ((resultAt w dst).eval v) (fun a b=>!a || b)) ((resultAt w dst).eval v)=_
    rw [gate_value,if_pos rfl,dvdNow,eqNow]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true,Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not,decide_eq_true_eq,
      Nat.dvd_iff_mod_eq_zero,imp_iff_not_or]

end Paper7.NativeDivisorTest
#print axioms Paper7.NativeDivisorTest.tested
