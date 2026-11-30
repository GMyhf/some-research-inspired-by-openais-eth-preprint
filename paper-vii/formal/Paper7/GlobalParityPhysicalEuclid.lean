import Paper7.GlobalParityWordEuclid
import Paper7.NormalBarrierTracePhysicalPush
import Paper7.PermissionBarePhysicalArithmetic

/-! A Euclid cancellation on an ordinary binary memory image. Bounded searches
for the two leading coefficients depend only on the old image and the public
width. Every output coefficient is written by the fixed relation compiler. -/
namespace Paper7.GlobalParityPhysicalEuclid
open Polynomial GlobalParityPolynomialEuclid GlobalParityWordEuclid
open NormalBarrier.BinaryModulus NormalBarrier.QuotientRecovery.BinaryBasis
open NormalBarrier.BinaryModulus.Physical QuadraticVerifier.RankReduction.Tape
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation PermissionBarePhysicalField
open scoped Classical

def Top (r : Row k) (h : Fin k) := entry r h=1 ∧ ∀ j : Fin k, h.val<j.val → entry r j=0

theorem height_top (r : Row k) (h : Fin k) : Top r h ↔ rowHeight r=h.val+1 := by
  classical
  rw [rowHeight_exact]
  have lo (i : Fin k) : (polyWord r).coeff i.val=entry r i := fromFn_coeff_low _ i.isLt
  constructor
  · rintro ⟨one,off⟩
    have hn : (polyWord r).coeff h.val≠0 := by rw [lo,one]; exact one_ne_zero
    have nz : polyWord r≠0 := fun z => hn (by simp [z])
    have bound : (polyWord r).natDegree ≤ h.val := natDegree_le_iff_coeff_eq_zero.mpr (by
      intro i hi; by_cases inside : i<k
      · exact (lo ⟨i,inside⟩).trans (off _ hi)
      · exact fromFn_coeff_high _ (by omega))
    rw [size,if_neg nz,bound.antisymm (le_natDegree_of_ne_zero hn)]
  · intro height
    have nz : polyWord r≠0 := by intro z; simp [size,z] at height
    rw [size,if_neg nz,Nat.add_right_cancel_iff] at height
    refine ⟨(lo h).symm.trans ?_,fun j hj => (lo j).symm.trans (coeff_eq_zero_of_natDegree_lt (height ▸ hj))⟩
    rw [←height]; exact (GlobalParityPolynomialEuclid.monic nz).coeff_natDegree

def digit (a j : Term d) : Rel d := .read (a.plus j)

theorem digit_truth (a j : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (r : Row k) (i : Fin k) (H : ℕ)
    (idx : j.eval v=i.val) (fit : a.eval v+k≤H) (word : Encodes m (a.eval v) r) :
    (digit a j).holds v m H ↔ entry r i=1 := by
  have hi := i.isLt
  change a.eval v+j.eval v<H ∧ m (a.eval v+j.eval v:ℕ)=true ↔ _
  rw [idx,word i]; simp only [bit,decide_eq_true_eq, show a.eval v+i.val<H by omega, true_and]

def highest (w a j : Term d) : Rel d := .and (digit a j) (.not (.ex w
  (.and (.pure_ (less j.up index)) (digit a.up index))))

theorem highest_truth (w a j : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (r : Row k) (i : Fin k) (H : ℕ)
    (width : w.eval v=k) (idx : j.eval v=i.val) (fit : a.eval v+k≤H) (word : Encodes m (a.eval v) r) :
    (highest w a j).holds v m H ↔ rowHeight r=i.val+1 := by
  rw [←height_top]; change _ ∧ ¬(∃ l<w.eval v, _ ∧ _) ↔ _
  rw [digit_truth a j v m r i H idx fit word,width]
  apply and_congr_right; intro _
  constructor
  · intro zero t ht
    rcases GlobalParityCoordinates.bit (entry r t) with z|o
    · exact z
    · apply False.elim; apply zero; refine ⟨t.val,t.isLt,?_,?_⟩
      · change (less j.up index).holds _
        rw [less_,Term.lifted,index_value,idx]; exact ht
      · exact (digit_truth a.up index (extend v t.val) m r t H (index_value ..)
          (by rw [Term.lifted];exact fit) (by rw [Term.lifted];exact word)).mpr o
  · rintro off ⟨l,hl,ord,on⟩
    change (less j.up index).holds _ at ord
    rw [less_,Term.lifted,index_value,idx] at ord
    have yes := (digit_truth a.up index (extend v l) m r ⟨l,hl⟩ H (index_value ..)
      (by rw [Term.lifted];exact fit) (by rw [Term.lifted];exact word)).mp on
    exact zero_ne_one ((off _ ord).symm.trans yes)

def allowed (ties : Bool) (p q : Term d) : Rel d :=
  if ties then .not (.pure_ (less p q)) else .pure_ (less q p)

def aligned (a j p q : Term d) : Rel d :=
  let delta := p.minus q
  .and (.not (.pure_ (less j delta))) (digit a (j.minus delta))

def correction (ties : Bool) (w a b j : Term d) : Rel d :=
  .ex w (.and (highest w.up a.up index) (.ex w.up
    (.and (highest w.up.up b.up.up index) (.and (allowed ties index.up index) (aligned b.up.up j.up.up index.up index)))))

def May (ties : Bool) (x y : ℕ) := if ties then y≤x else y<x

theorem allowed_truth (ties : Bool) (p q : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (H : ℕ) :
    (allowed ties p q).holds v m H ↔ May ties (p.eval v) (q.eval v) := by
  cases ties <;>simp [allowed,May,Rel.holds,less_]

theorem aligned_truth (a j p q : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (r : Row k) (i : Fin k) (H : ℕ)
    (idx : j.eval v=i.val) (fit : a.eval v+k≤H) (word : Encodes m (a.eval v) r) :
    (aligned a j p q).holds v m H ↔ entry (shifted r (p.eval v-q.eval v)) i=1 := by
  let delta := p.eval v-q.eval v
  have value : (p.minus q).eval v=delta := rfl
  change ¬(less j (p.minus q)).holds v ∧ (digit a (j.minus (p.minus q))).holds v m H ↔ _
  rw [less_,idx,value,GlobalParityWordEuclid.shifted,entry_packed]
  by_cases room : delta ≤ i.val
  · rw [dif_pos room]
    have bound : i.val-delta<k := by have hi:=i.isLt; omega
    have shiftpos : (j.minus (p.minus q)).eval v = (⟨i.val-delta,bound⟩ : Fin k).val := by change j.eval v-(p.minus q).eval v=_; rw [idx,value]
    rw [digit_truth a (j.minus (p.minus q)) v m r ⟨i.val-delta,bound⟩ H shiftpos fit word]
    simp [room, delta]
  · rw [dif_neg room]; simp [room]

/-- The nonzero parity correction is exactly the shifted coefficient of the
smaller nonzero operand, with one orientation chosen for ties. -/
theorem correction_truth (ties : Bool) (w a b j : Term d) (v : Fin d→ℕ) (m : ℤ→Bool)
    (x y : Row k) (i : Fin k) (H : ℕ) (width : w.eval v=k) (idx : j.eval v=i.val)
    (af : a.eval v+k≤H) (bf : b.eval v+k≤H) (ax : Encodes m (a.eval v) x) (by_ : Encodes m (b.eval v) y) :
    (correction ties w a b j).holds v m H ↔
      rowHeight x≠0 ∧ rowHeight y≠0 ∧ May ties (rowHeight x) (rowHeight y) ∧ entry (shifted y (rowHeight x-rowHeight y)) i=1 := by
  change (∃ p<w.eval v, (highest w.up a.up index).holds (extend v p) m H ∧
    ∃ q<w.up.eval (extend v p), (highest w.up.up b.up.up index).holds (extend (extend v p) q) m H ∧ _ ∧ _) ↔ _
  rw [width]
  have hp (p : Fin k) : (highest w.up a.up index).holds (extend v p.val) m H ↔ rowHeight x=p.val+1 :=
    highest_truth _ _ _ _ _ _ _ _ (by rw [Term.lifted,width]) (index_value ..)
      (by rw [Term.lifted];exact af) (by rw [Term.lifted];exact ax)
  have hq (p : ℕ) (q : Fin k) : (highest w.up.up b.up.up index).holds (extend (extend v p) q.val) m H ↔ rowHeight y=q.val+1 :=
    highest_truth _ _ _ _ _ _ _ _ (by rw [Term.lifted,Term.lifted,width]) (index_value ..)
      (by rw [Term.lifted,Term.lifted];exact bf) (by rw [Term.lifted,Term.lifted];exact by_)
  have allow (p q : ℕ) : (allowed ties index.up index).holds (extend (extend v p) q) m H ↔ May ties p q := by
    rw [allowed_truth,Term.lifted,index_value,index_value]
  have align (p q : ℕ) : (aligned b.up.up j.up.up index.up index).holds (extend (extend v p) q) m H ↔
      entry (shifted y (p-q)) i=1 := by
    rw [aligned_truth _ _ _ _ _ _ y i H (by rw [Term.lifted,Term.lifted,idx])
      (by rw [Term.lifted,Term.lifted];exact bf) (by rw [Term.lifted,Term.lifted];exact by_),Term.lifted,index_value,index_value]
  have plus (p q : ℕ) : May ties (p+1) (q+1) ↔ May ties p q := by cases ties <;>simp [May]
  constructor
  · rintro ⟨p,pk,pt,q,qk,qt,ord,yes⟩
    rw [Term.lifted,width] at qk
    rw [(hp ⟨p,pk⟩).mp pt,(hq p ⟨q,qk⟩).mp qt,Nat.add_sub_add_right]
    exact ⟨Nat.succ_ne_zero _,Nat.succ_ne_zero _,(plus _ _).mpr ((allow _ _).mp ord),(align _ _).mp yes⟩
  · rintro ⟨nx,ny,ord,yes⟩
    have xb : rowHeight x≤k := (rowHeight_exact x).trans_le (GlobalParityModularFrobenius.residue_size x)
    have yb : rowHeight y≤k := (rowHeight_exact y).trans_le (GlobalParityModularFrobenius.residue_size y)
    let p : Fin k := ⟨rowHeight x-1,by omega⟩; let q : Fin k := ⟨rowHeight y-1,by omega⟩
    have px : rowHeight x=p.val+1 := by dsimp [p]; omega
    have qy : rowHeight y=q.val+1 := by dsimp [q]; omega
    rw [px,qy] at ord; rw [px,qy,Nat.add_sub_add_right] at yes
    exact ⟨p.val,p.isLt,(hp p).mpr px,q.val,by rw [Term.lifted,width];exact q.isLt,(hq _ q).mpr qy,
      (allow _ _).mpr ((plus _ _).mp ord),(align _ _).mpr yes⟩

#print axioms correction_truth
end Paper7.GlobalParityPhysicalEuclid
