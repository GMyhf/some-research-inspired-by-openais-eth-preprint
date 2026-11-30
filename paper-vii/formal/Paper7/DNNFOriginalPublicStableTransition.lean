import Paper7.DNNFOriginalPublicStableMembership
import Paper7.WordMultiTapeCuboidReadOnly

/-! Each successive physical slice is the filtered suffix of the child
bank. Previous slices, including public validity and name bits, are
strictly below the cells being filled. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
open BitStream SourceTape SourceTape.BagSource BagScan
open WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Formula Origins.Operand

def pos (b w a t h j : ℕ):=Cuboid.index b w (a+1) t h j
def tape (old : ℤ→Bool) (b w : ℕ) (xs ys : List (Fin m)):=
  Cuboid.view old b w (addressWidth m+1) (fun t h j=>packed (remain xs ys w t) h j)
def prev (b w a t h j : Term d) : Formula d:=.bit (Cuboid.operand b w (inc a) t h j)
def atDigit (base a u j : Term d) : Formula d:=.bit (digit base a u j)

theorem old_slot (X a u j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (b w : ℕ) (xs ys : List (Fin m))
    (width : a.eval v=addressWidth m) (hi:u.eval v<w) (hj:j.eval v<a.eval v+1) (low:location (X.eval v) (a.eval v) w≤b)
    (data : BankAt old (X.eval v) w xs) (dst : ℕ) (room:b≤dst) :
    (atDigit X a u j).Yields v (tape old b w xs ys) dst (packed xs (u.eval v) (j.eval v)):=by
  have bound:cell (X.eval v) (a.eval v) (u.eval v) (j.eval v)<b:=(data_before hi hj).trans_le low
  apply bit_yields
  · rw [digit_value];exact bound.trans_le room
  · rw [digit_value]
    have prior:=Cuboid.view_before old b w (addressWidth m+1) (fun t h j=>packed (remain xs ys w t) h j) _ bound
    exact prior.symm.trans (by rw [width] at hj ⊢;exact data _ hi _ hj)

theorem last_slot (b w a t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (xs ys : List (Fin m))
    (width : a.eval v=addressWidth m) (hh:h.eval v<w.eval v) (hj:j.eval v<a.eval v+1) (out row : ℕ) :
    (prev b w a t h j).Yields v (tape old (b.eval v) (w.eval v) xs ys)
      (pos (b.eval v) (w.eval v) (a.eval v) (t.eval v+1) out row)
      (packed (remain xs ys (w.eval v) (t.eval v)) (h.eval v) (j.eval v)):=by
  apply bit_yields
  · rw [Cuboid.operand_value];exact Cuboid.before_next _ _ _ _ _ _ _ _ hh hj
  · rw [Cuboid.operand_value];change tape old (b.eval v) (w.eval v) xs ys (pos _ _ (a.eval v) _ _ _)=_
    rw [width] at hj ⊢;exact Cuboid.view_cell _ _ _ _ _ _ _ _ hh hj

def dec (t : Term d):=t.minus (.constant 1)
def step (X Y b w a q t h j : Term d):=
  let u:=w.minus (inc t)
  choose (allowed X Y a q u) (whenEq h zero (atDigit X a u j) (prev b w a t (dec h) j)) (prev b w a t h j)

theorem unit_step (X Y b w a q t h j : Term d) (v : Fin d→ℕ) (old : ℤ→Bool) (xs ys : List (Fin m))
    (width : a.eval v=addressWidth m) (ht:t.eval v<w.eval v) (hh:h.eval v<w.eval v) (hj:j.eval v<a.eval v+1)
    (size : ys.length≤q.eval v) (oldX : BankAt old (X.eval v) (w.eval v) xs) (oldY : BankAt old (Y.eval v) (q.eval v) ys)
    (low : location (X.eval v) (a.eval v) (w.eval v)≤b.eval v) (high : location (Y.eval v) (a.eval v) (q.eval v)≤b.eval v):
    (step X Y b w a q t h j).Yields v (tape old (b.eval v) (w.eval v) xs ys)
      (pos (b.eval v) (w.eval v) (a.eval v) (t.eval v+1) (h.eval v) (j.eval v))
      (packed (remain xs ys (w.eval v) (t.eval v+1)) (h.eval v) (j.eval v)):=by
  let u:=w.minus (inc t)
  let dst:=pos (b.eval v) (w.eval v) (a.eval v) (t.eval v+1) (h.eval v) (j.eval v)
  let mem:=tape old (b.eval v) (w.eval v) xs ys
  have room:b.eval v≤dst:=by unfold dst pos Cuboid.index;omega
  have iu:u.eval v=w.eval v-(t.eval v+1):=rfl
  have valid:u.eval v<w.eval v:=by rw [iu];omega
  have previous_:agree (b.eval v) old mem:=Cuboid.view_before old (b.eval v) (w.eval v) (addressWidth m+1) _
  have key:=allow_result X Y a q u v mem xs ys (w.eval v) dst width valid size
    (transfer xs old mem _ _ _ (width ▸ low) previous_ oldX) (transfer ys old mem _ _ _ (width ▸ high) previous_ oldY) (low.trans room) (high.trans room)
  have top:=old_slot X a u j v old (b.eval v) (w.eval v) xs ys width valid hj low oldX dst room
  have last_:=last_slot b w a t h j v old xs ys width hh hj (h.eval v) (j.eval v)
  have less:(dec h).eval v<w.eval v:=by change h.eval v-1<w.eval v;omega
  have before:=last_slot b w a t (dec h) j v old xs ys width less hj (h.eval v) (j.eval v)
  rw [transition xs ys (w.eval v) (t.eval v) (h.eval v) (j.eval v) ht]
  exact choose_yields _ _ _ key (lift_eq h zero _ _ top before) last_

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.StableFilter.unit_step
