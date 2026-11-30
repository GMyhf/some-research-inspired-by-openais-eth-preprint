import Paper7.QuadraticVerifierPhysicalBanks

namespace Paper7.QuadraticVerifier.RankReduction.Physical
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter

def markEnd (S marks : Term k):=(marks.plus S).plus (.constant 2)
def closePhase (N S src base marks : Term k):Family k:=
  .seq (machineRows N S src base) (markers N S (lastBank N S base) marks)
def phase (M S src base marks next : Term k):Family k:=
  let N:=M.plus (.constant 1)
  .seq (closePhase N S src base marks) (generateChild M S src (lastBank N S base) next)

theorem grow {qs : List (Poly n)} {m : ℤ→Bool} {a b start : ℕ} (h:Bank m a start qs) (f:a≤b):Bank m b start qs:=
  lift_bank h (fun _ _=>rfl) f

structure Closed (m old : ℤ→Bool) (qs : List (Poly n)) (start base e marks limit : ℕ) : Prop where
  inputs : Bank m limit start qs
  mixed : Bank m limit e (sortedRows qs.length qs)
  tags : ∀i<qs.length+2,m (marks+i:ℕ)=tagBit (sortedRows qs.length qs) i
  saved : agree base m old

theorem close_value (N S src base marks : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly n))
    (dim:N.eval v=n) (size:S.eval v=qs.length) (space:src.eval v+qs.length*polyCells n≤base.eval v)
    (later:(scratch N S base).eval v≤marks.eval v) (data:Bank old (base.eval v) (src.eval v) qs):
    Closed (rows 0 old ((closePhase N S src base marks).rows v)) old qs (src.eval v) (base.eval v)
      ((lastBank N S base).eval v) (marks.eval v) ((markEnd S marks).eval v):=by
  let E:=sortedRows qs.length qs;let m:=rows 0 old ((machineRows N S src base).rows v)
  have bounds:=gauss_banks N S src base v old qs dim size space data
  have EC:Bank m (marks.eval v) ((lastBank N S base).eval v) E:=grow bounds.1 later
  have SC:Bank m (marks.eval v) (src.eval v) qs:=grow bounds.2.1 later
  have length_:E.length=qs.length:=row_count _ _ le_rfl
  have next:=actual_markers N S (lastBank N S base) marks v m E dim (size.trans length_.symm) EC
  have max_:marks.eval v≤(markEnd S marks).eval v:=by change marks.eval v≤marks.eval v+S.eval v+2;omega
  have pre:base.eval v≤marks.eval v:=by
    apply le_trans _ later;rw [scratch_eq];exact Nat.le_add_right ..
  simp only [closePhase,Family.rows,Flat.rows_append]
  exact ⟨lift_bank SC (fun _ hi=>(next.2 _ hi).symm) max_,lift_bank EC (fun _ hi=>(next.2 _ hi).symm) max_,
    fun i hi=>next.1 i (hi.trans_eq (congrArg (·+2) length_.symm)),
    fun i hi=>(next.2 i (hi.trans_le pre)).trans (bounds.2.2 i hi)⟩

structure Advanced (m old : ℤ→Bool) (qs : List (Poly (n+1))) (base e marks next limit : ℕ) : Prop where
  children : Bank m limit next (childRows (sortedRows qs.length qs) qs)
  mixed : Bank m limit e (sortedRows qs.length qs)
  tags : ∀i<qs.length+2,m (marks+i:ℕ)=tagBit (sortedRows qs.length qs) i
  saved : agree base m old

theorem phase_value (M S src base marks next : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly (n+1)))
    (dim:M.eval v=n) (size:S.eval v=qs.length) (space:src.eval v+qs.length*polyCells (n+1)≤base.eval v)
    (later:(scratch (M.plus (.constant 1)) S base).eval v≤marks.eval v) (tail:(markEnd S marks).eval v≤next.eval v)
    (data:Bank old (base.eval v) (src.eval v) qs):
    Advanced (rows 0 old ((phase M S src base marks next).rows v)) old qs (base.eval v) ((lastBank (M.plus (.constant 1)) S base).eval v)
      (marks.eval v) (next.eval v) ((endRect S (widthT M) next).eval v):=by
  let N:=M.plus (.constant 1);let E:=sortedRows qs.length qs
  let m:=rows 0 old ((closePhase N S src base marks).rows v)
  have p:N.eval v=n+1:=by change M.eval v+1=n+1;rw [dim]
  have len:E.length=qs.length:=row_count _ _ le_rfl
  have prepared:=close_value N S src base marks v old qs p size space later data
  have root:Bank m (next.eval v) (src.eval v) qs:=grow prepared.inputs tail
  have inner:Bank m (next.eval v) ((lastBank N S base).eval v) E:=grow prepared.mixed tail
  have result:=actual_child M S src (lastBank N S base) next v m qs E dim size len.symm root inner
  let W:=polyCells n
  have end_:(endRect S (widthT M) next).eval v=next.eval v+qs.length*W:=by
    simp only [endRect,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value,dim,size,W]
  have endLE:next.eval v≤(endRect S (widthT M) next).eval v:=by rw [end_];omega
  have afterG:base.eval v≤next.eval v:=by
    apply le_trans _ (le_trans later _)
    · rw [scratch_eq];exact Nat.le_add_right ..
    · apply le_trans _ tail;change marks.eval v≤marks.eval v+S.eval v+2;omega
  simp only [phase,Family.rows,Flat.rows_append]
  refine ⟨?_,lift_bank inner (fun _ hi=>(result.2 _ hi).symm) endLE,?_,fun i hi=>(result.2 i (hi.trans_le afterG)).trans (prepared.saved i hi)⟩
  · intro i j hj
    have r:i.val<qs.length:=by simpa only [childRows,List.length_map] using i.isLt
    have h:=result.1 i.val r j hj
    have byte:=child_read E qs ⟨i.val,r⟩ j
    have ct:=Nat.mul_le_mul_right W (Nat.succ_le_of_lt r)
    rw [Nat.succ_mul] at ct
    refine ⟨?_,?_⟩
    · rw [end_];change next.eval v+i.val*W+j<next.eval v+qs.length*W;change j<W at hj;omega
    · rw [entry,List.getElem?_eq_getElem r] at h;exact h.trans byte
  · intro i hi
    have lt:marks.eval v+i<next.eval v:=by
      apply Nat.lt_of_lt_of_le _ tail
      change marks.eval v+i<marks.eval v+S.eval v+2;rw [size];omega
    exact (result.2 _ lt).trans (prepared.tags i hi)

end Paper7.QuadraticVerifier.RankReduction.Physical
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.phase_value

