import Paper7.NativeBinaryGeometrySplit
import Paper7.NativeBinaryCopy
import Paper7.NativeAffineWord
import Paper7.FinitePrecisionEffective

/-! Zero extension of a received low word, an in-place multiply-add into
its parent's wider accumulator, and the final exact public high slice. -/
namespace Paper7.NativeDfsOrigin.WordRows
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def widen (n w a d:Term h):Family h:=
  .seq (copyTemplate n a d) (zeroTemplate (w.minus n) (d.plus n))

theorem widened (n w a d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool) (x:Word (n.eval v))
    (width:n.eval v≤w.eval v) (source:a.eval v+n.eval v≤d.eval v) (raw:view m (a.eval v) (n.eval v)=encode _ x):
    let out:=rows 0 m ((widen n w a d).rows v)
    (∀i:ℕ,i<d.eval v → out i=m i) ∧ view out (d.eval v) (w.eval v)=encode _ (x.val:Word (w.eval v)):=by
  let H:=w.eval v;let K:=n.eval v;let D:=d.eval v;let A:=a.eval v
  let c:=rows 0 m (copyRows K A D);let f:=rows 0 c (zeroRows (H-K) (D+K))
  have keep (i:ℕ) (hi:i<D+K):f i=c i:=map_old _ _ _ _ _ _ _ hi
  have low_:view f D K=encode _ x:=(below_view c f (D+K) _ _ keep le_rfl).trans ((copy_value K A D m (Or.inl source)).trans raw)
  have upper:view f (D+K) (H-K)=List.replicate (H-K) false:=by rw [show view f _ _=_ from zero_value (H-K) (D+K) c,low_zero]
  simp only [widen,Family.rows,rows_append,copy_template,zero_template,Term.plus,Term.minus,Term.eval,Bin.eval]
  refine ⟨fun i hi=>(keep i (by omega)).trans (copy_other _ _ _ _ m (Or.inl hi)),?_⟩
  change view f D H=encode H (x.val:Word H)
  rw [encode_cast,show H=K+(H-K) by omega,view_append,NativeBinaryGeometrySplit.low_split,Nat.div_eq_of_lt (ZMod.val_lt x),low_zero,low_,upper]
  rfl

def update (n w src scale dst d:Term h):Family h:=
  let tmp:=d.plus w;let a:=NativeAffineWord.resultAt w tmp
  .seq (widen n w src d) (.seq (NativeAffineWord.program w scale d dst tmp) (copyTemplate w a dst))

theorem updated (n w src scale dst d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (x:Word (n.eval v)) (c z:Word (w.eval v)) (width:n.eval v≤w.eval v)
    (source:src.eval v+n.eval v≤d.eval v) (coef:scale.eval v+w.eval v≤d.eval v) (old:dst.eval v+w.eval v≤d.eval v)
    (raw:view m (src.eval v) (n.eval v)=encode _ x) (factor:view m (scale.eval v) (w.eval v)=encode _ c)
    (sum_:view m (dst.eval v) (w.eval v)=encode _ z):
    let out:=rows 0 m ((update n w src scale dst d).rows v)
    (∀i:ℕ,i<d.eval v → (i < dst.eval v ∨ dst.eval v + w.eval v ≤ i) → out i=m i) ∧
      view out (dst.eval v) (w.eval v)=encode _ (c*(x.val:Word (w.eval v))+z):=by
  let t:=d.plus w;let p:=(NativeAffineWord.resultAt w t).eval v;let W:=w.eval v;let D:=d.eval v;let Z:=dst.eval v
  let s:=rows 0 m ((widen n w src d).rows v);let y:=rows 0 s ((NativeAffineWord.program w scale d dst t).rows v)
  have we:=widened n w src d v m x width source raw
  have later:t.eval v=D+W:=rfl
  have cv: view s (scale.eval v) W=encode _ c:=(below_view m s D _ _ we.1 coef).trans factor
  have zv: view s Z W=encode _ z:=(below_view m s D _ _ we.1 old).trans sum_
  have compute:=NativeAffineWord.computed w scale d dst t v s c (x.val:Word W) z (by omega) le_rfl (by omega) cv we.2 zv
  have at_:D≤p:=by
    dsimp only [p,NativeAffineWord.resultAt,NativeAffineWord.carry,NativeAffineWord.productAt]
    simp only [Term.plus,Term.eval,Bin.eval,acc_term,acc,t,D];omega
  simp only [update,Family.rows,rows_append,copy_template]
  exact ⟨fun i hi away=>(copy_other W p Z i y away).trans ((compute.2 i (by omega)).trans (we.1 i hi)),
    (copy_value W p Z y (Or.inr (old.trans at_))).trans compute.1⟩

theorem upper_slice (m:ℤ→Bool) (a p B:ℕ) (x:Word (B+p)) (word_:view m a (B+p)=encode _ x):
    view m (a+B) p=encode p (publicShift p B x):=by
  rw [encode,NativeBinaryGeometrySplit.low_split,view_append] at word_
  have left_: (view m a B).length=B:=view_length ..
  have right_: (BitStream.low B x.val []).length=B:=by simp only [BitStream.low_length,List.length_nil,Nat.add_zero]
  have eq_:=congrArg (List.drop B) word_
  rw [List.drop_left' left_,List.drop_left' right_] at eq_
  rw [publicShift,encode_cast];exact eq_
end Paper7.NativeDfsOrigin.WordRows
#print axioms Paper7.NativeDfsOrigin.WordRows.updated
#print axioms Paper7.NativeDfsOrigin.WordRows.upper_slice
