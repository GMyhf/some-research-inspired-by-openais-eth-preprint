import Paper7.NativeSignedInput
import Paper7.NativeBinaryReverse

namespace Paper7.NativeSignedOutput
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision

def width (k:Term h):Term h:=k.plus (.constant 1)
def magnitudeAt (k d:Term h):Term h:=PermissionGaussianNegate.oT (width k) d
def output (k d:Term h):Term h:=(magnitudeAt k d).plus (width k)
def family (k a d:Term h):Family h:=
  .seq (PermissionGaussianNegate.emit (width k) a (a.plus k) d)
    (.seq (NativeBinaryReverse.code (width k) (magnitudeAt k d) ((output k d).plus (.constant 1)))
      (gateTemplate (a.plus k) (a.plus k) (output k d) (fun bit _=>bit)))

theorem computed (k a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℤ)
    (small:z.natAbs<2^k.eval v) (fit:a.eval v+(k.eval v+1)≤d.eval v)
    (raw:view m (a.eval v) (k.eval v+1)=encode (k.eval v+1) (z:Word (k.eval v+1))):
    let out:=rows 0 m ((family k a d).rows v)
    view out ((output k d).eval v) ((k.eval v+1)+1)=PermissionDivisionSign.neg z::
      (BitStream.low (k.eval v+1) z.natAbs []).reverse ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let p:=k.eval v+1
  let mag:=PermissionGaussianNegate.out p (d.eval v)
  let one:=rows 0 m (PermissionGaussianNegate.code_ p (a.eval v) (a.eval v+k.eval v) (d.eval v))
  have magv:(magnitudeAt k d).eval v=mag:=by
    simp only [magnitudeAt,width,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,Term.plus,
      Term.eval,Bin.eval,Term.times_value,mag,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,
      PermissionGaussianNegate.scratch,p]
  have outv:(output k d).eval v=mag+p:=by simp only [output,Term.plus,Term.eval,Bin.eval,magv,width,p]
  have wv:(width k).eval v=p:=rfl
  have lower:d.eval v≤mag:=by
    dsimp only [mag,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]
    omega
  have absolute:view one mag p=BitStream.low p z.natAbs []:=
    PermissionGaussianNegate.absolute (k.eval v) (a.eval v) (d.eval v) m z small fit raw
  have old:∀j:ℕ,j<d.eval v → one j=m j:=PermissionGaussianNegate.before p (a.eval v) (a.eval v+k.eval v) (d.eval v) m
  have rev:=NativeBinaryReverse.reversed (width k) (magnitudeAt k d) ((output k d).plus (.constant 1)) v one
    (by simp only [magv,outv,wv,Term.plus,Term.eval,Bin.eval];omega)
  let two:=rows 0 one ((NativeBinaryReverse.code (width k) (magnitudeAt k d) ((output k d).plus (.constant 1))).rows v)
  have body:view two (mag+p+1) p=(BitStream.low p z.natAbs []).reverse:=by
    have h:=rev.1
    rw [wv,magv] at h
    change view two ((output k d).eval v+1) p=(view one mag p).reverse at h
    rw [outv] at h
    exact h.trans (congrArg List.reverse absolute)
  have kept:∀j:ℕ,j<d.eval v → two j=m j:=by
    intro j hj
    apply (rev.2 j ?_).trans (old j hj)
    change j<(output k d).eval v+1
    rw [outv]
    omega
  have sign_:two (a.eval v+k.eval v:ℕ)=PermissionDivisionSign.neg z:=
    (kept _ (by omega)).trans (PermissionGaussianSignedWord.memory_sign (k.eval v) (a.eval v) m z small raw)
  let last_:=writeRow 0 two (gate (a.eval v+k.eval v) (a.eval v+k.eval v) (mag+p) (fun bit _=>bit))
  have signout:last_ (mag+p:ℕ)=PermissionDivisionSign.neg z:=by simp only [last_,gate_value,if_true,sign_]
  have tail_:view last_ (mag+p+1) p=view two (mag+p+1) p:=by
    apply view_congr
    intro j _
    simp only [last_,gate_value]
    rw [if_neg (by omega)]
  have all_:view last_ (mag+p) (p+1)=PermissionDivisionSign.neg z::(BitStream.low p z.natAbs []).reverse:=by
    rw [view,signout,tail_,body]
  simp only [family,Family.rows,rows_append,PermissionGaussianNegate.printed,gateTemplate,rows,
    Term.plus,Term.eval,Bin.eval,wv,outv]
  refine ⟨all_,?_⟩
  intro j hj
  change last_ j=m j
  dsimp only [last_]
  rw [gate_value,if_neg (by omega)]
  exact kept j hj

end Paper7.NativeSignedOutput
#print axioms Paper7.NativeSignedOutput.computed
