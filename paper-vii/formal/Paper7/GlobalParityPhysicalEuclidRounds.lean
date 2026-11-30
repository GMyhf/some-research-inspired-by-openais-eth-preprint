import Paper7.GlobalParityPhysicalEuclid
import Paper7.GlobalParityModulusPowerStep

/-! Simultaneous Euclid updates on binary memory, with a fresh pair of
bounded operand windows per round. -/
namespace Paper7.GlobalParityPhysicalEuclidRounds
open GlobalParityPhysicalEuclid GlobalParityWordEuclid GlobalParityModulusPowerStep
open NormalBarrier.BinaryModulus NormalBarrier.BinaryModulus.Physical NormalBarrier.QuotientRecovery.BinaryBasis
open QuadraticVerifier.RankReduction.Tape PermissionBareRecordRelation
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open scoped Classical

def live (ties : Bool) (x y : Row h) := rowHeight x≠0 ∧ rowHeight y≠0 ∧ May ties (rowHeight x) (rowHeight y)

noncomputable def side (ties : Bool) (x y : Row h) := if live ties x y then xorShift x y (rowHeight x-rowHeight y) else x

theorem round_sides (x y : Row h) : GlobalParityWordEuclid.round (x,y)=(side true x y,side false y x) := by
  by_cases z : rowHeight x=0
  · simp [GlobalParityWordEuclid.round,side,live,z]
  by_cases t : rowHeight y=0
  · simp [GlobalParityWordEuclid.round,side,live,t]
  by_cases le : rowHeight y≤rowHeight x
  · simp [GlobalParityWordEuclid.round,side,live,May,z,t,le,not_lt_of_ge le]
  · simp [GlobalParityWordEuclid.round,side,live,May,z,t,le,lt_of_not_ge le]

def updater (ties : Bool) (w a b j : Term d) : Rel d :=
  Physical.parity (digit a j) (correction ties w a b j)

theorem updater_truth (ties : Bool) (w a b j : Term d) (v : Fin d→ℕ) (m : ℤ→Bool)
    (x y : Row k) (i : Fin k) (H : ℕ) (width : w.eval v=k) (idx : j.eval v=i.val)
    (af : a.eval v+k≤H) (bf : b.eval v+k≤H) (ax : Encodes m (a.eval v) x) (by_ : Encodes m (b.eval v) y) :
    decide ((updater ties w a b j).holds v m H)=bit (entry (side ties x y) i) := by
  rw [updater,parity_truth]
  have dval : decide ((digit a j).holds v m H)=bit (entry x i) := by
    apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq,bit,decide_eq_true_eq]; exact digit_truth a j v m x i H idx af ax
  rw [dval]; let d:=rowHeight x-rowHeight y
  have orig := correction_truth ties w a b j v m x y i H width idx af bf ax by_
  have corr : (correction ties w a b j).holds v m H ↔ live ties x y ∧ entry (GlobalParityWordEuclid.shifted y d) i=1 := by
    rw [orig]; unfold live; tauto
  by_cases yes : live ties x y
  · have cv : decide ((correction ties w a b j).holds v m H)=bit (entry (GlobalParityWordEuclid.shifted y d) i) := by
      apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq,bit,decide_eq_true_eq,corr]; simp [yes]
    rw [cv,side,if_pos yes,xorShift,entry_add,bit_add]
  · have no := mt (fun h => (corr.mp h).1) yes
    rw [decide_eq_false no,side,if_neg yes,Bool.xor_false]

def writeSide (ties : Bool) (w a b dest : Term d) : Family d :=
  NativeGraphCounter.fill w dest dest (updater ties w.up a.up b.up index)

theorem side_written (ties : Bool) (w a b dest : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (x y : Row k)
    (width : w.eval v=k) (af : a.eval v+k≤dest.eval v) (bf : b.eval v+k≤dest.eval v)
    (ax : Encodes m (a.eval v) x) (by_ : Encodes m (b.eval v) y) :
    let z:=rows 0 m ((writeSide ties w a b dest).rows v)
    agree (dest.eval v) z m ∧ Encodes z (dest.eval v) (side ties x y) := by
  have fill:=NativeGraphCounter.filled w dest dest (updater ties w.up a.up b.up index) v m le_rfl
  refine ⟨fill.1,?_⟩; intro i
  apply (fill.2 i.val (by rw [width];exact i.isLt)).trans
  exact updater_truth _ _ _ _ _ _ _ x y i _ ((Term.lifted ..).trans width) (index_value ..)
    (by rw [Term.lifted];exact af) (by rw [Term.lifted];exact bf) (by rw [Term.lifted];exact ax) (by rw [Term.lifted];exact by_)

def twiceW (w : Term d) := w.plus w
def nextPair (w a : Term d) : Family d :=
  let b := a.plus w
  let out := a.plus (twiceW w)
  .seq (writeSide true w a b out) (writeSide false w b a (out.plus w))

theorem pair_written (w a : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (s : Row k×Row k)
    (width : w.eval v=k) (first : Encodes m (a.eval v) s.1) (second : Encodes m (a.eval v+k) s.2) :
    let z:=rows 0 m ((nextPair w a).rows v); let b:=a.eval v+(k+k)
    agree b z m ∧ Encodes z b (GlobalParityWordEuclid.round s).1 ∧ Encodes z (b+k) (GlobalParityWordEuclid.round s).2 := by
  let b:=a.plus w;let out:=a.plus (twiceW w);let next:=out.plus w
  let m1:=rows 0 m ((writeSide true w a b out).rows v)
  have bv : b.eval v=a.eval v+k := by change _+w.eval v=_;rw [width]
  have ov : out.eval v=a.eval v+(k+k) := by change _+(w.eval v+w.eval v)=_;rw [width]
  have nv : next.eval v=out.eval v+k := by change _+w.eval v=_;rw [width]
  have left := side_written true w a b out v m s.1 s.2 width (by omega) (by omega) first (bv.symm ▸ second)
  have ax : Encodes m1 (a.eval v) s.1 := keepWord left.1 (by omega) first
  have by_ : Encodes m1 (b.eval v) s.2 := keepWord left.1 (by omega) (bv.symm ▸ second)
  have right := side_written false w b a next v m1 s.2 s.1 width (by omega) (by omega) by_ ax
  rw [nv] at right
  simp only [nextPair,Family.rows,rows_append]
  rw [←ov,show GlobalParityWordEuclid.round s=(side true s.1 s.2,side false s.2 s.1) from round_sides ..]
  exact ⟨fun i hi=>(right.1 i (by omega)).trans (left.1 i hi),keepWord right.1 le_rfl left.2,right.2⟩

def place (w a j : Term d) := a.plus ((twiceW w).times j)

theorem place_value (w a j : Term d) (v : Fin d→ℕ) :
    (place w a j).eval v=a.eval v+(w.eval v+w.eval v)*j.eval v := by
  change _+((twiceW w).times j).eval v=_;rw [Term.times_value];rfl

def many (w a count : Term d) : Family d := .each count (nextPair w.up (place w.up a.up index))

theorem many_written (w a count : Term d) (v : Fin d→ℕ) (m : ℤ→Bool) (s : Row k×Row k)
    (width : w.eval v=k) (first : Encodes m (a.eval v) s.1) (second : Encodes m (a.eval v+k) s.2) :
    let z:=rows 0 m ((many w a count).rows v); let b:=(place w a count).eval v
    agree (a.eval v) z m ∧ Encodes z b (GlobalParityWordEuclid.rounds s (count.eval v)).1 ∧
        Encodes z (b+k) (GlobalParityWordEuclid.rounds s (count.eval v)).2 := by
  let loc:=fun j=>a.eval v+(k+k)*j
  let F:=nextPair w.up (place w.up a.up (index:Term (d+1)))
  let inv:=fun j z=>agree (a.eval v) z m ∧ Encodes z (loc j) (GlobalParityWordEuclid.rounds s j).1 ∧
      Encodes z (loc j+k) (GlobalParityWordEuclid.rounds s j).2
  have init : inv 0 m := by simpa only [inv,loc,Nat.mul_zero,Nat.add_zero,GlobalParityWordEuclid.rounds] using
    (show agree (a.eval v) m m ∧ _ ∧ _ from ⟨fun _ _=>rfl,first,second⟩)
  have next (j : ℕ) (_ : j<count.eval v) (z : ℤ→Bool) (h : inv j z) : inv (j+1) (rows 0 z (F.rows (extend v j))) := by
    let p:=place w.up a.up (index:Term (d+1)); let u:=extend v j
    have loc_ : p.eval u=loc j := by simp only [p,u,loc,place_value,Term.lifted,index_value,width]
    have new_ := pair_written w.up p u z (GlobalParityWordEuclid.rounds s j) ((Term.lifted ..).trans width)
      (loc_.symm ▸ h.2.1) (by rw [loc_];exact h.2.2)
    rw [loc_] at new_
    have stepEq : loc (j+1)=loc j+(k+k) := by simp only [loc,Nat.mul_succ,Nat.add_assoc]
    have bound : a.eval v≤loc j := Nat.le_add_right ..
    refine ⟨fun i hi=>(new_.1 i (by omega)).trans (h.1 i hi),?_,?_⟩ <;> rw [stepEq] <;> first | exact new_.2.1 | exact new_.2.2
  rw [place_value,width]; exact NativeGraphCounter.folded F count v m inv init next

#print axioms many_written
end Paper7.GlobalParityPhysicalEuclidRounds
