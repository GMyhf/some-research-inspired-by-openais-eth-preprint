import Paper7.NativeRationalHalvingLoop
import Paper7.NativeRationalLocalization

namespace Paper7.NativeRationalLocalProgram
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def invertAt (w d:Term h):Term h:=d.plus ((.constant 2:Term h).times w)
def inverseAt (w d:Term h):Term h:=NativeWordNewton.accumulator w (invertAt w d)
def zeroAt (w d:Term h):Term h:=(inverseAt w d).plus w
def productAt (w d:Term h):Term h:=(zeroAt w d).plus w
def product (w d:Term h):Term h:=NativeAffineWord.resultAt w (productAt w d)
def finalAt (w d:Term h):Term h:=(product w d).plus w
def output (w d:Term h):Term h:=NativeAffineWord.resultAt w (finalAt w d)
def program (b w num den d:Term h):Family h:=
  .seq (NativeRationalHalving.program b w den d (invertAt w d))
    (.seq (NativeWordNewton.program w d (invertAt w d))
      (.seq (zeroTemplate w (zeroAt w d))
        (.seq (NativeAffineWord.program w num (d.plus w) (zeroAt w d) (productAt w d))
          (NativeAffineWord.program w (product w d) (inverseAt w d) (zeroAt w d) (finalAt w d)))))

theorem computed (b w num den d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (A:ℤ) (D:ℕ)
    (positive:0<D) (height:D≤2^b.eval v) (wide:b.eval v<w.eval v)
    (af:num.eval v+w.eval v≤d.eval v) (df:den.eval v+w.eval v≤d.eval v)
    (ab:view m (num.eval v) (w.eval v)=encode (w.eval v) (A:Word (w.eval v)))
    (db:view m (den.eval v) (w.eval v)=BitStream.low (w.eval v) D []):
    let out:=rows 0 m ((program b w num den d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧
      ∃t o,t≤b.eval v ∧ Odd o ∧ D=2^t*o ∧
        view out ((output w d).eval v) (w.eval v)=
          encode (w.eval v) (((2:Word (w.eval v))^(b.eval v-t)*(A:Word (w.eval v)))*Ring.inverse (o:Word (w.eval v))):=by
  have iv:(invertAt w d).eval v=d.eval v+2*w.eval v:=by
    simp only [invertAt,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have nv:(inverseAt w d).eval v=(invertAt w d).eval v+3*w.eval v:=by
    simp only [inverseAt,NativeWordNewton.accumulator,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have zv:(zeroAt w d).eval v=(inverseAt w d).eval v+w.eval v:=rfl
  have pv:(productAt w d).eval v=(zeroAt w d).eval v+w.eval v:=rfl
  have pl:(productAt w d).eval v≤(product w d).eval v:=NativeWordNewton.affine_later w (productAt w d) v
  have fv:(finalAt w d).eval v=(product w d).eval v+w.eval v:=rfl
  let s1:=rows 0 m ((NativeRationalHalving.program b w den d (invertAt w d)).rows v)
  let s2:=rows 0 s1 ((NativeWordNewton.program w d (invertAt w d)).rows v)
  let s3:=rows 0 s2 (zeroRows (w.eval v) ((zeroAt w d).eval v))
  let s4:=rows 0 s3 ((NativeAffineWord.program w num (d.plus w) (zeroAt w d) (productAt w d)).rows v)
  have factor:=NativeRationalHalving.factored b w den d (invertAt w d) v m D positive height wide df (by omega) db
  obtain ⟨t,o,within,odd_,eq_,halves⟩:=factor.2
  have pair:=NativeRationalHalving.split_bits s1 (d.eval v) (w.eval v) (o,2^(b.eval v-t)) halves
  have inv:=NativeWordNewton.inverted w d (invertAt w d) v s1 o odd_ (by omega) pair.1
  have old2:∀i:ℕ,i<d.eval v → s2 i=m i:=fun i hi=>(inv.1 i (by omega)).trans (factor.1 i hi)
  have anum2:view s2 (num.eval v) (w.eval v)=encode (w.eval v) (A:Word (w.eval v)):=
    (below_view m s2 (d.eval v) _ _ old2 af).trans ab
  have power2:view s2 (d.eval v+w.eval v) (w.eval v)=encode (w.eval v) ((2:Word (w.eval v))^(b.eval v-t)):=by
    have h:=(below_view s1 s2 ((invertAt w d).eval v) _ _ inv.1 (by omega)).trans pair.2
    have cast_:encode (w.eval v) ((2:Word (w.eval v))^(b.eval v-t))=BitStream.low (w.eval v) (2^(b.eval v-t)) []:=by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using encode_cast (w.eval v) (2^(b.eval v-t))
    exact h.trans cast_.symm
  have old3:∀i:ℕ,i<(zeroAt w d).eval v → s3 i=s2 i:=fun i hi=>map_old _ _ _ _ _ s2 i hi
  have anum3:view s3 (num.eval v) (w.eval v)=encode (w.eval v) (A:Word (w.eval v)):=
    (below_view s2 s3 ((zeroAt w d).eval v) _ _ old3 (by omega)).trans anum2
  have power3:view s3 (d.eval v+w.eval v) (w.eval v)=encode (w.eval v) ((2:Word (w.eval v))^(b.eval v-t)):=
    (below_view s2 s3 ((zeroAt w d).eval v) _ _ old3 (by omega)).trans power2
  have inv3:view s3 ((inverseAt w d).eval v) (w.eval v)=encode (w.eval v) (Ring.inverse (o:Word (w.eval v))):=
    (below_view s2 s3 ((zeroAt w d).eval v) _ _ old3 (by omega)).trans inv.2
  have zero3:view s3 ((zeroAt w d).eval v) (w.eval v)=encode (w.eval v) 0:=by
    simpa only [encode,ZMod.val_zero] using zero_value (w.eval v) ((zeroAt w d).eval v) s2
  have first:=NativeAffineWord.computed w num (d.plus w) (zeroAt w d) (productAt w d) v s3
    (A:Word (w.eval v)) ((2:Word (w.eval v))^(b.eval v-t)) 0 (by omega)
    (by change d.eval v+w.eval v+w.eval v≤_;omega) (by omega) anum3 power3 zero3
  have inv4:view s4 ((inverseAt w d).eval v) (w.eval v)=encode (w.eval v) (Ring.inverse (o:Word (w.eval v))):=
    (below_view s3 s4 ((productAt w d).eval v) _ _ first.2 (by omega)).trans inv3
  have zero4:view s4 ((zeroAt w d).eval v) (w.eval v)=encode (w.eval v) 0:=
    (below_view s3 s4 ((productAt w d).eval v) _ _ first.2 (by omega)).trans zero3
  have last_:=NativeAffineWord.computed w (product w d) (inverseAt w d) (zeroAt w d) (finalAt w d) v s4
    ((A:Word (w.eval v))*(2:Word (w.eval v))^(b.eval v-t)+0) (Ring.inverse (o:Word (w.eval v))) 0
    (by omega) (by omega) (by omega) first.1 inv4 zero4
  have answer:view (rows 0 s4 ((NativeAffineWord.program w (product w d) (inverseAt w d) (zeroAt w d) (finalAt w d)).rows v))
      ((output w d).eval v) (w.eval v)=
      encode (w.eval v) (((2:Word (w.eval v))^(b.eval v-t)*(A:Word (w.eval v)))*Ring.inverse (o:Word (w.eval v))):=by
    simpa only [add_zero,mul_comm (A:Word (w.eval v))] using last_.1
  simp only [program,Family.rows,rows_append,zero_template]
  refine ⟨?_,t,o,within,odd_,eq_,answer⟩
  intro i hi
  exact (last_.2 i (by omega)).trans ((first.2 i (by omega)).trans ((old3 i (by omega)).trans (old2 i hi)))

end Paper7.NativeRationalLocalProgram
#print axioms Paper7.NativeRationalLocalProgram.computed
