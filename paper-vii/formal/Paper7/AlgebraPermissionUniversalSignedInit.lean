import Paper7.AlgebraPermissionUniversalPascalTemplate
import Paper7.AlgebraPermissionUniversalDigits

/-! Initialise the signed Horner accumulator using only actual bits.
An ordinary full subtraction forms q-1 from the modulus word and a
written unit; the source sign bit masks that result before copying it. -/
namespace Paper7.PermissionUniversalSignedInit
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter PermissionUniversalPascal

def code (w a f b d:ℕ):List Row:=
  let W:=w+1
  one w d++subRows W b d (d+W) (d+3*W)++maskRows W (d+2*W) f (d+3*W+4)++copyRows W (d+3*W+4) a

theorem old (w a f b d:ℕ) (m:ℤ→Bool) (ha:a+(w+1)≤d) (hb:b+(w+1)≤a) (j:ℕ) (hj:j<a):
    rows 0 m (code w a f b d) j=m j:=by
  rw [code,rows_append,rows_append,rows_append,copy_other _ _ _ _ _ (Or.inl hj),
    show rows 0 _ (maskRows _ _ _ _) j=_ from map_old _ _ _ _ _ _ j (by omega),
    sub_old _ _ _ _ _ _ (by omega) (by omega) j (by omega),one_old _ _ _ j (by omega)]

theorem value (w a f b d q:ℕ) (m:ℤ→Bool) (ha:a+(w+1)≤d) (hb:b+(w+1)≤a) (hf:f<a)
    (positive:0<q) (room:q<2^(w+1)) (bq:view m b (w+1)=BitStream.low (w+1) q []):
    view (rows 0 m (code w a f b d)) a (w+1)=BitStream.low (w+1) (if m f then q-1 else 0) []:=by
  let W:=w+1
  let z:=rows 0 m (one w d)
  let v:=rows 0 z (subRows W b d (d+W) (d+3*W))
  have prev (i:ℕ) (hi:i<d):z i=m i:=one_old w d m i hi
  have qv:view z b W=BitStream.low W q []:=(below_view m z d b W prev (by omega)).trans bq
  have two:1<2^W:=Nat.one_lt_two_pow (by dsimp [W];omega)
  have diff:=sub_value W b d (d+W) (d+3*W) q 1 z (by dsimp [W];omega) le_rfl (by omega) two qv (one_value w d m)
  have location:d+W+W=d+2*W:=by omega
  have eq:q+(2^W-1-1)+1=2^W+(q-1):=by omega
  have fits:q-1<2^W:=by change q<2^W at room;omega
  rw [location,←low_mod W (q+(2^W-1-1)+1),eq,Nat.add_mod_left,Nat.mod_eq_of_lt fits] at diff
  have sign:v f=m f:=(sub_old _ _ _ _ _ z (by omega) (by omega) f (by omega)).trans (prev f (by omega))
  rw [code,rows_append,rows_append,rows_append]
  change view (rows 0 (rows 0 v (maskRows W (d+2*W) f (d+3*W+4))) (copyRows W (d+3*W+4) a)) a W=_
  rw [copy_value _ _ _ _ (Or.inr (by dsimp [W];omega))]
  cases yes:m f
  · exact mask_zero W _ _ _ v (by omega) (by omega) (sign.trans yes)
  · exact (mask_copy W _ _ _ v (by omega) (by omega) (sign.trans yes)).trans diff

def template (w a f b d:Term k):Family k:=
  let W:=w.plus (.constant 1)
  let dst:=d.plus ((Term.constant 2).times W)
  let s:=d.plus ((Term.constant 3).times W)
  .seq (.seq (.seq (single w d) (subTemplate W b d (d.plus W) s)) (maskTemplate W dst f (s.plus (.constant 4))))
    (copyTemplate W (s.plus (.constant 4)) a)

theorem generated (w a f b d:Term k) (v:Fin k→ℕ):
    (template w a f b d).rows v=code (w.eval v) (a.eval v) (f.eval v) (b.eval v) (d.eval v):=by
  simp only [template,Family.rows,single_rows,sub_template,mask_template,copy_template,code,Term.plus,Term.eval,Bin.eval,Term.times_value]

#print axioms value
#print axioms generated
end Paper7.PermissionUniversalSignedInit
