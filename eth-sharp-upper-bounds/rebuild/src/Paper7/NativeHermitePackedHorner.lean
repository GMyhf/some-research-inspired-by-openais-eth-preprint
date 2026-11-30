import Paper7.NativeHermitePackedPolynomial
import Paper7.NativeRadixEvaluate

/-! Unpack every required signed Taylor coefficient and substitute the
original negative node. The Horner modulus is X+x, with x read from
the same physical input word that generated the nodal products. -/
noncomputable section
namespace Paper7.NativeHermiteMachine
open HermiteEmitter HermiteEmitter.Expr NativeBinary FinitePrecision NativeComplexity.IntegerWeightCode
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat Polynomial

theorem horner_digits (P:Expr) (m:ℕ) (x:ℤ):evalDigits (-x) ((List.range m).map P.poly.coeff)=horner (get (P.dense m)) (-x) m 0:=by
  rw [NativeSignedRadix.eval_range,horner_spec]
  apply Finset.sum_congr rfl;intro i hi
  rw [Nat.zero_add,get_lt _ (Finset.mem_range.mp hi),dense_spec P m ⟨i,Finset.mem_range.mp hi⟩]

def afterDigits (k w count d:Term h):Term h:=(NativeSignedRadix.resultAt k count d).plus (w.times count)
def packedHorner (k w count a x d:Term h):Family h:=
  .seq (NativeSignedRadix.decodeProgram k w count a d)
    (NativeMonicHorner.program w (.constant 0) x (afterDigits k w count d) (NativeSignedRadix.resultAt k count d) count)

theorem horner_value (P:Expr) (k w count a x d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (node:ℤ)
    (small:∀j<count.eval v,(P.poly.coeff j).natAbs<2^k.eval v)
    (fit:a.eval v+(k.eval v+1)*count.eval v≤d.eval v) (xf:x.eval v+w.eval v≤d.eval v)
    (orig:view m (x.eval v) (w.eval v)=encode _ (node:Word (w.eval v)))
    (packed:view m (a.eval v) ((k.eval v+1)*count.eval v)=encode _ (P.scalar ((2:ℤ)^(k.eval v+1)):Word ((k.eval v+1)*count.eval v))):
    let out:=rows 0 m ((packedHorner k w count a x d).rows v)
    (∀j:ℕ,j<d.eval v → out j=m j) ∧
      view out ((afterDigits k w count d).eval v) (w.eval v)=encode _ (horner (get (P.dense (count.eval v))) (-node) (count.eval v) 0:Word (w.eval v)):=by
  let u:=rows 0 m ((NativeSignedRadix.decodeProgram k w count a d).rows v)
  let target:=afterDigits k w count d;let data_:=NativeSignedRadix.resultAt k count d
  have prior:=unpacked P k w count a d v m fit small packed
  have location:target.eval v=data_.eval v+w.eval v*count.eval v:=by simp only [target,afterDigits,Term.plus,Term.eval,Bin.eval,Term.times_value,data_]
  have bound:d.eval v≤target.eval v:=by
    have t:d.eval v≤data_.eval v:=by change d.eval v≤d.eval v+_+_+4;omega
    rw [location];exact t.trans (Nat.le_add_right ..)
  have arg:view u (x.eval v) (w.eval v)=encode _ (node:Word (w.eval v)):= (below_view m u _ _ _ prior.1 xf).trans orig
  have hs:=NativeMonicHorner.program_computed w (.constant 0) x target data_ count v u (fun _=>node) P.poly.coeff
    (by change x.eval v+w.eval v*(0+1)≤_;rw [Nat.zero_add,Nat.mul_one];exact xf.trans bound)
    location.ge (fun j=>by have h:j.val=0:=by have:=j.isLt;change j.val<1 at this;omega
                           simpa only [h,Nat.mul_zero,Nat.add_zero] using arg) prior.2
  have final_:=hs.2 0
  change view _ (target.eval v+w.eval v*0) (w.eval v)=_ at final_
  rw [Nat.mul_zero,Nat.add_zero] at final_
  have reduction:=NativeRadixEvaluate.linear_modulus (-node) ((List.range (count.eval v)).map P.poly.coeff)
  rw [neg_neg] at reduction
  simp only [packedHorner,Family.rows,rows_append]
  exact ⟨fun j hj=>(hs.1 j (hj.trans_le bound)).trans (prior.1 j hj),
    final_.trans (congrArg (fun z:ℤ=>encode (w.eval v) (z:Word (w.eval v))) (reduction.trans (horner_digits P _ node)))⟩

end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.horner_value
