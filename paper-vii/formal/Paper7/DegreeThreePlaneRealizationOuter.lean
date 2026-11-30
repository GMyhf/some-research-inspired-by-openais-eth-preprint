import Paper7.DegreeThreePlaneOuterSkeleton

/-! The variable-port frontier is the actual last processed occurrence of a
variable. Monotonicity of the bank order makes two consecutive uses
adjacent. At the full prefix, liveness supplies every final variable wire. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.Outer
open OuterSkeleton
open scoped Classical
open Finset
variable {n m:ℕ} (T:ExactTable n m)
abbrev Time:=Fin (3*m)
def used (t:ℕ) (v:Fin n):Finset (Time (m:=m)):=univ.filter (fun i=>i.val<t ∧ owner T i=v)
@[simp] theorem mem_used (t:ℕ) (v:Fin n) (i:Time (m:=m)):i∈used T t v ↔ i.val<t ∧ owner T i=v:=by simp [used]
def left (t:ℕ) (v:Fin n):Address T:=if h:(used T t v).Nonempty then .half false ((used T t v).max' h) 0 else .base (Base.variable_ v 0)
@[simp] theorem left_zero (v:Fin n):left T 0 v=.base (Base.variable_ v 0):=by simp [left,used]
theorem used_step (i:Time (m:=m)) (v:Fin n):used T (i.val+1) v=if owner T i=v then insert i (used T i.val v) else used T i.val v:=by
  ext j
  by_cases h:owner T i=v <;>by_cases e:j=i
  · subst j;simp [h]
  · have ne:j.val≠i.val:=fun s=>e (Fin.ext s)
    simp only [if_pos h,mem_used,mem_insert, e,false_or];omega
  · subst j;simp [h]
  · have ne:j.val≠i.val:=fun s=>e (Fin.ext s)
    simp only [if_neg h,mem_used];omega
theorem left_step (i:Time (m:=m)) (v:Fin n):left T (i.val+1) v=if owner T i=v then .half false i 0 else left T i.val v:=by
  by_cases h:owner T i=v
  · have mem:i∈used T (i.val+1) v:=(mem_used ..).mpr ⟨Nat.lt_succ_self _,h⟩
    have some_:(used T (i.val+1) v).Nonempty:=⟨i,mem⟩
    have eq_:(used T (i.val+1) v).max' some_=i:=le_antisymm
      (by have l:=((mem_used ..).mp ((used T (i.val+1) v).max'_mem some_)).1;exact Nat.le_of_lt_succ l)
      (Finset.le_max' _ _ mem)
    rw [left,dif_pos some_,eq_,if_pos h]
  · have eq_:used T (i.val+1) v=used T i.val v:=by rw [used_step,if_neg h]
    unfold left;rw [eq_,if_neg h]
theorem inlet (i:Time (m:=m)):Step T (left T i.val (owner T i)) (.half false i 3):=by
  let S:=used T i.val (owner T i)
  by_cases seen:S.Nonempty
  · let j:=S.max' seen
    have mem (a:Time (m:=m)):a∈S ↔ a.val < i.val ∧ owner T a=owner T i:=mem_used ..
    have ⟨before,same⟩:=mem j |>.mp (Finset.max'_mem _ seen)
    have next:j.val+1=i.val:=by
      by_contra ne
      have gap:j.val+1 < i.val:=by omega
      let k:Time (m:=m):=⟨j.val+1,gap.trans i.isLt⟩
      have left_:j < k :=Nat.lt_succ_self _
      have right_:k < i :=gap
      have equal_:owner T k=owner T i:=by
        apply Fin.ext;apply le_antisymm (owner_order T right_)
        rw [←same];exact owner_order T left_
      have z:=Finset.le_max' S k ((mem k).mpr ⟨gap,equal_⟩)
      exact (not_le_of_gt left_) z
    change Step T (if h:S.Nonempty then _ else _) _
    rw [dif_pos seen]
    exact .varNext j i next same
  · have first_:first T i:=by
      intro j lt eq;exact seen ⟨j,(mem_used ..).mpr ⟨lt,eq⟩⟩
    change Step T (if h:S.Nonempty then _ else _) _
    rw [dif_neg seen];exact .varIn i first_
theorem address_owner (v:Fin n) (live:T.Live):∃i:Time (m:=m),owner T i=v:=by
  obtain ⟨c,j,eq⟩:=live v
  let a:Fin (3*m):=(finProdFinEquiv (c,j)).cast (Nat.mul_comm ..)
  obtain ⟨i,h⟩:=(addresses T).surjective a
  have occ:occurrence T i=(c,j):=by
    unfold occurrence
    change (addresses T) i=a at h
    have e:(dest T i).cast (Nat.mul_comm ..)=finProdFinEquiv (c,j):=by
      apply Fin.ext;exact congrArg (Fin.val : Fin (3*m)→ℕ) h
    rw [e,Equiv.symm_apply_apply]
  exact ⟨i,by unfold owner;rw [occ];exact eq⟩
theorem outlet (v:Fin n) (live:T.Live):Step T (left T (3*m) v) (.base (Base.variable_ v 1)):=by
  obtain ⟨j,hj⟩:=address_owner T v live
  let S:=used T (3*m) v
  have mem (a:Time (m:=m)):a∈S ↔ owner T a=v:=by simp [S]
  have non:S.Nonempty:=⟨j,(mem j).mpr hj⟩
  let i:=S.max' non
  have val:=((mem i).mp (Finset.max'_mem _ non))
  have finish:last_ T i:=by
    intro k after_ eq
    exact (not_le_of_gt after_) (Finset.le_max' _ k ((mem k).mpr (eq.symm.trans val)))
  change Step T (if h:S.Nonempty then _ else _) _
  rw [dif_pos non]
  have e:Step T (.half false i 0) (.base (Base.variable_ (owner T i) 1)):=.varOut i finish
  rw [val] at e;exact e
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.Outer
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.Outer.inlet
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Realization.Outer.outlet

