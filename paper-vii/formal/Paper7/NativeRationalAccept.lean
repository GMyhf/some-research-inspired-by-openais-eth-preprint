import Paper7.NativeSignedOutput
import Paper7.NativeBinaryCompareTemplate
import Paper7.AlgebraPermissionDivisionBits

namespace Paper7.NativeRationalAccept
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def width (k:Term h):Term h:=k.plus (.constant 1)
def magnitude (k d:Term h):Term h:=PermissionGaussianNegate.oT (width k) d
def first (k d:Term h):Term h:=(magnitude k d).plus (width k)
def second (k d:Term h):Term h:=(first k d).plus (.constant 3)
def flag (k d:Term h):Term h:=(second k d).plus (.constant 3)
def program (k a b bound d:Term h):Family h:=
  .seq (PermissionGaussianNegate.emit (width k) a (a.plus k) d)
    (.seq (lessTemplate (width k) bound (magnitude k d) (first k d))
      (.seq (lessTemplate (width k) bound b (second k d))
        (gateTemplate (first k d) (second k d) (flag k d) (fun x y=>!x && !y))))

theorem computed (k a b bound d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z:ℤ) (B A:ℕ)
    (zs:z.natAbs<2^k.eval v) (bs:B<2^(k.eval v+1)) (as_:A<2^(k.eval v+1))
    (af:a.eval v+(k.eval v+1)≤d.eval v) (bf:b.eval v+(k.eval v+1)≤d.eval v)
    (tf:bound.eval v+(k.eval v+1)≤d.eval v)
    (ab:view m (a.eval v) (k.eval v+1)=encode (k.eval v+1) (z:Word (k.eval v+1)))
    (bb:view m (b.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) B [])
    (tb:view m (bound.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) A []):
    let out:=rows 0 m ((program k a b bound d).rows v)
    out ((flag k d).eval v)=decide (z.natAbs≤A ∧ B≤A) ∧
      ∀j:ℕ,j<d.eval v → out j=m j:=by
  let W:=k.eval v+1
  let mag:=PermissionGaussianNegate.out W (d.eval v)
  let s1:=rows 0 m (PermissionGaussianNegate.code_ W (a.eval v) (a.eval v+k.eval v) (d.eval v))
  let s2:=rows 0 s1 (lessRows W (bound.eval v) mag (mag+W))
  let s3:=rows 0 s2 (lessRows W (bound.eval v) (b.eval v) (mag+W+3))
  have wv:(width k).eval v=W:=rfl
  have mv:(magnitude k d).eval v=mag:=by
    simp only [magnitude,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,
      Term.plus,Term.eval,Bin.eval,Term.times_value,wv,mag,PermissionGaussianNegate.out,
      PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]
  have fv:(first k d).eval v=mag+W:=by simp only [first,Term.plus,Term.eval,Bin.eval,mv,wv]
  have sv:(second k d).eval v=mag+W+3:=by simp only [second,Term.plus,Term.eval,Bin.eval,fv]
  have ov:(flag k d).eval v=mag+W+3+3:=by simp only [flag,Term.plus,Term.eval,Bin.eval,sv]
  have lower:d.eval v≤mag:=by
    dsimp only [mag,PermissionGaussianNegate.out,PermissionGaussianNegate.mux,PermissionGaussianNegate.scratch]
    omega
  have abs_:view s1 mag W=BitStream.low W z.natAbs []:=PermissionGaussianNegate.absolute (k.eval v) (a.eval v) (d.eval v) m z zs af ab
  have old1:∀j:ℕ,j<d.eval v → s1 j=m j:=PermissionGaussianNegate.before W (a.eval v) (a.eval v+k.eval v) (d.eval v) m
  have t1:view s1 (bound.eval v) W=BitStream.low W A []:=
    (below_view m s1 (d.eval v) _ _ old1 tf).trans tb
  have abswidth:z.natAbs<2^W:=zs.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [W];omega))
  have f1:s2 (mag+W:ℕ)=decide (A<z.natAbs):=less_value W (bound.eval v) mag (mag+W) A z.natAbs s1
    (by dsimp [W] at *;omega) le_rfl as_ abswidth t1 abs_
  have old2:∀j:ℕ,j<mag+W → s2 j=s1 j:=PermissionDivisionBits.less_old W (bound.eval v) mag (mag+W) s1
    (by dsimp [W] at *;omega) le_rfl
  have before:∀j:ℕ,j<d.eval v → s2 j=m j:=fun j hj=>(old2 j (by omega)).trans (old1 j hj)
  have t2:view s2 (bound.eval v) W=BitStream.low W A []:=(below_view m s2 (d.eval v) _ _ before tf).trans tb
  have b2:view s2 (b.eval v) W=BitStream.low W B []:=(below_view m s2 (d.eval v) _ _ before bf).trans bb
  have f2:s3 (mag+W+3:ℕ)=decide (A<B):=less_value W (bound.eval v) (b.eval v) (mag+W+3) A B s2
    (by dsimp [W] at *;omega) (by dsimp [W] at *;omega) as_ bs t2 b2
  have old3:∀j:ℕ,j<mag+W+3 → s3 j=s2 j:=PermissionDivisionBits.less_old W (bound.eval v) (b.eval v) (mag+W+3) s2
    (by dsimp [W] at *;omega) (by dsimp [W] at *;omega)
  have keepflag:s3 (mag+W:ℕ)=decide (A<z.natAbs):=(old3 _ (by omega)).trans f1
  have run_:rows 0 m ((program k a b bound d).rows v)=
      writeRow 0 s3 (gate (mag+W) (mag+W+3) (mag+W+3+3) (fun x y=>!x && !y)):=by
    simp only [program,Family.rows,rows_append,PermissionGaussianNegate.printed,less_template,
      gateTemplate,gate,rows,Term.plus,Term.eval,Bin.eval,wv,mv,fv,sv,ov,s3,s2,s1]
  dsimp only
  rw [run_,ov]
  constructor
  · rw [gate_value,if_pos rfl,keepflag,f2]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  · intro j hj
    rw [gate_value,if_neg (by omega)]
    exact (old3 j (by omega)).trans (before j hj)

end Paper7.NativeRationalAccept
#print axioms Paper7.NativeRationalAccept.computed
