import Paper7.PermissionBareColumnHoles

/-! A chronological old endpoint names its own place. Each vacant
place takes its unique numerical complement rank. The resulting
partition covers the entire array, including all unused columns. -/
namespace Paper7.PermissionBareWholeSlots
open PermissionBareSegmentBits PermissionBareVacantRows PermissionExposedFirstFit
open PermissionBareVacancyRank PermissionExposedCompactRank
variable {q:ℕ} [NeZero q]

def arraySize (q H:ℕ):=(4096*q)*span q H
def holeCount (R K H:ℕ) (es:ℕ→Pair q):=rank (vacant R K es H) (arraySize q H)

theorem capacity_ (R K H:ℕ) (es:ℕ→Pair q) (room:R≤H) (fit:∀i:Fin K,∀b,ordinal R es i.val b<R):
    holeCount R K H es+2*K=arraySize q H:=by
  by_cases k:Nonempty (Fin K)
  · obtain ⟨i⟩:=k
    have hp:0<H:=Nat.zero_lt_of_lt ((fit i false).trans_le room)
    have all_:=column_count R K H es fit room hp (4096*q)
    have full:Fintype.card {i:Fin K // 4096*(color R es i.val).val<4096*q}=K:=by
      let e:{i:Fin K // 4096*(color R es i.val).val<4096*q}≃Fin K:={
        toFun:=Subtype.val
        invFun:=fun i=>⟨i,Nat.mul_lt_mul_of_pos_left (color R es i.val).isLt (by decide)⟩
        left_inv:=fun _=>rfl
        right_inv:=fun _=>rfl}
      exact (Fintype.card_congr e).trans (Fintype.card_fin _)
    rw [full] at all_;exact all_
  · have empty:K=0:=by by_contra h;exact k ⟨⟨0,Nat.pos_of_ne_zero h⟩⟩
    subst K
    have flag (i:ℕ):vacant R 0 es H i=true:=by rw [vacancy,complete _ _ _ _ _ fit];simp
    have all_ (j:ℕ):rank (vacant R 0 es H) j=j:=by
      induction j with | zero=>rfl | succ j ih=>rw [step,ih,flag];rfl
    simp [holeCount,all_]

def moving (R K H:ℕ) (es:ℕ→Pair q) (fit:∀i:Fin K,∀b,ordinal R es i.val b<H)
    (a:Fin K×Bool):Fin (arraySize q H):=
  ⟨wire R es H (a.1.val,a.2),by
    have h:=ordered_column R es H (a.1.val,a.2) (fit ..)
    have hi:4096*(color R es a.1.val).val<4096*q:=Nat.mul_lt_mul_of_pos_left (color R es a.1.val).isLt (by decide)
    have pos:0<span q H:=Nat.mul_pos (Nat.mul_pos (by decide) (NeZero.pos q)) (Nat.zero_lt_of_lt (fit a.1 a.2))
    exact (Nat.div_lt_iff_lt_mul pos).mp (h.trans_lt hi)⟩

noncomputable def partition (R K H:ℕ) (es:ℕ→Pair q) (room:R≤H) (fit:∀i:Fin K,∀b,ordinal R es i.val b<R):
    ((Fin K×Bool)⊕Fin (holeCount R K H es))≃Fin (arraySize q H):=by
  let n:=arraySize q H;let f:=vacant R K es H
  let move:=moving R K H es (fun i b=>(fit i b).trans_le room)
  let inv:Fin (holeCount R K H es)→mark f n:=(number f n).symm
  let map_:((Fin K×Bool)⊕Fin (holeCount R K H es))→Fin n:=Sum.elim move (fun t=>(inv t).val)
  apply Equiv.ofBijective map_
  apply (Fintype.bijective_iff_surjective_and_card map_).mpr
  constructor
  · intro i;by_cases h:f i.val=true
    · let j:mark f n:=⟨i,h⟩
      exact ⟨.inr (number f n j),congrArg Subtype.val ((number f n).symm_apply_apply j)⟩
    · obtain ⟨j,b,eq⟩:=(complete R K H es _ fit).mp (by classical exact Classical.not_not.mp (fun miss=>h ((vacancy ..).mpr miss)))
      exact ⟨.inl (j,b),Fin.ext eq⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    rw [Fintype.card_fin];have count_:=capacity_ R K H es room fit;change _=arraySize q H;omega

end Paper7.PermissionBareWholeSlots
#print axioms Paper7.PermissionBareWholeSlots.partition
