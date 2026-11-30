import Paper7.NativeRationalAccept
import Paper7.NativeRationalSelection
import Paper7.NativeRationalPairBits
import Paper7.NativeEuclidRound

namespace Paper7.NativeRationalSelectRound
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def width (k:Term h):Term h:=k.plus (.constant 1)
def size (k:Term h):Term h:=(.constant 2:Term h).times (width k)
def work (k acc:Term h):Term h:=acc.plus (size k)
def flag (k acc:Term h):Term h:=NativeRationalAccept.flag k (work k acc)
def mux (k acc:Term h):Term h:=(flag k acc).plus (.constant 1)
def selectedAt (k acc:Term h):Term h:=(mux k acc).plus ((.constant 2:Term h).times (size k))
def program (k data bound acc:Term h):Family h:=
  .seq (NativeRationalAccept.program k data (data.plus (width k)) bound (work k acc))
    (.seq (muxTemplate (size k) data acc (flag k acc) (mux k acc))
      (copyTemplate (size k) (selectedAt k acc) acc))

theorem later (k d:Term h) (v:Fin h→ℕ):d.eval v≤(NativeRationalAccept.flag k d).eval v:=by
  simp only [NativeRationalAccept.flag,NativeRationalAccept.second,NativeRationalAccept.first,
    NativeRationalAccept.magnitude,PermissionGaussianNegate.oT,PermissionGaussianNegate.mT,
    Term.plus,Term.eval,Bin.eval,Term.times_value]
  omega

theorem computed (k data bound acc:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (z prior:ℤ×ℕ) (A:ℕ)
    (zs:z.1.natAbs<2^k.eval v) (bs:z.2<2^(k.eval v+1)) (as_:A<2^(k.eval v+1))
    (df:data.eval v+2*(k.eval v+1)≤acc.eval v) (tf:bound.eval v+(k.eval v+1)≤acc.eval v)
    (zb:view m (data.eval v) (2*(k.eval v+1))=NativeRational.pairBits (k.eval v+1) z)
    (old:view m (acc.eval v) (2*(k.eval v+1))=NativeRational.pairBits (k.eval v+1) prior)
    (tb:view m (bound.eval v) (k.eval v+1)=BitStream.low (k.eval v+1) A []):
    let out:=rows 0 m ((program k data bound acc).rows v)
    (∀i:ℕ,i<acc.eval v → out i=m i) ∧
      view out (acc.eval v) (2*(k.eval v+1))=
        NativeRational.pairBits (k.eval v+1) (if NativeRational.Fits A z then z else prior):=by
  let W:=k.eval v+1
  have wv:(width k).eval v=W:=rfl
  have sz:(size k).eval v=2*W:=by simp only [size,Term.times_value,Term.eval,wv]
  have workv:(work k acc).eval v=acc.eval v+2*W:=by simp only [work,Term.plus,Term.eval,Bin.eval,sz]
  have lower:(work k acc).eval v≤(flag k acc).eval v:=later k (work k acc) v
  have mv:(mux k acc).eval v=(flag k acc).eval v+1:=rfl
  have ov:(selectedAt k acc).eval v=(mux k acc).eval v+2*(2*W):=by
    simp only [selectedAt,Term.plus,Term.eval,Bin.eval,Term.times_value,sz]
  let one:=rows 0 m ((NativeRationalAccept.program k data (data.plus (width k)) bound (work k acc)).rows v)
  let two:=rows 0 one (muxRows (2*W) (data.eval v) (acc.eval v) ((flag k acc).eval v) ((mux k acc).eval v))
  have fields:=NativeRational.pairBits_split m (data.eval v) W z zb
  have accept:=NativeRationalAccept.computed k data (data.plus (width k)) bound (work k acc) v m z.1 z.2 A zs bs as_
    (by dsimp [W] at *;omega)
    (by change data.eval v+W+W≤_;omega)
    (by dsimp [W] at *;omega) fields.1 fields.2 tb
  have znow:view one (data.eval v) (2*W)=NativeRational.pairBits W z:=
    (below_view m one ((work k acc).eval v) _ _ accept.2 (by dsimp [W] at *;omega)).trans zb
  have pnow:view one (acc.eval v) (2*W)=NativeRational.pairBits W prior:=
    (below_view m one ((work k acc).eval v) _ _ accept.2 (by omega)).trans old
  have muxed:view two ((selectedAt k acc).eval v) (2*W)=
      NativeRational.pairBits W (if NativeRational.Fits A z then z else prior):=by
    rw [ov]
    have h:=mux_value (2*W) (data.eval v) (acc.eval v) ((flag k acc).eval v) ((mux k acc).eval v) one
      (by dsimp [W] at *;omega) (by omega) (by omega)
    have accepted:one ((flag k acc).eval v)=decide (NativeRational.Fits A z):=accept.1
    rw [znow,pnow,accepted] at h
    simp only [decide_eq_true_eq] at h
    by_cases yes:NativeRational.Fits A z
    · simpa only [if_pos yes] using h
    · simpa only [if_neg yes] using h
  have same:∀i:ℕ,i<acc.eval v → two i=m i:=fun i hi=>
    (mux_old _ _ _ _ _ one i (by omega)).trans (accept.2 i (by omega))
  simp only [program,Family.rows,rows_append,mux_template,copy_template,sz]
  exact ⟨fun i hi=>(copy_other _ _ _ _ two (Or.inl hi)).trans (same i hi),
    (copy_value _ _ _ two (Or.inr (by omega))).trans muxed⟩

end Paper7.NativeRationalSelectRound
#print axioms Paper7.NativeRationalSelectRound.computed
