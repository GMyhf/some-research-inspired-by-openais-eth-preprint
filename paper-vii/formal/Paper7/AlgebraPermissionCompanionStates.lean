import Paper7.AlgebraPermissionCompanionLayout

/-! Correctness of all chronological companion cells, including all
earlier rows after producing the last requested power. -/
namespace Paper7.PermissionCompanionStates
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision
  PermissionCompanionCell PermissionCompanionLayout

theorem state_at {w n:ℕ} (c:Fin (n+1)→Word w) (r k:ℕ) (hk:k<n+1):
    stateWord c (r*(n+1)+k)=PermissionCompanion.power c r ⟨k,hk⟩:=by
  dsimp only [stateWord];congr 1
  · exact (PermissionCoordinateInput.digits r k _ hk).1
  · apply Fin.ext;exact (PermissionCoordinateInput.digits r k _ hk).2

theorem next_cell {w n:ℕ} (c:Fin (n+1)→Word w) (u z r k:ℕ) (hk:k<n+1) (m:ℤ→Bool)
    (fits:u+w*(n+1)≤z) (raw:∀i:Fin (n+1),view m (u+w*i.val) w=encode w (c i))
    (zero:view m z w=encode w 0) (earlier:∀j,r*(n+1)+k>j → view m (output w z j) w=encode w (stateWord c j)):
    let t:=r*(n+1)+k;let m':=rows 0 m (stage w n u z r k)
    (∀j:ℕ,j<base w z t → m' j=m j) ∧ view m' (output w z t) w=encode w (stateWord c t):=by
  let e:=n+1
  let t:=r*e+k
  let d:=base w z t
  have zz:z+w≤d:=Nat.le_add_right _ _
  have input:u+w*k+w≤d:=by
    have h:=Nat.mul_le_mul_left w hk;rw [Nat.mul_succ] at h;omega
  dsimp only;rw [state_at c r k hk]
  cases r with
  | zero=>
    simp only [stage,Nat.zero_mul,Nat.zero_add]
    have h:=seed w z (base w z k) (decide (k=0)) m (Nat.le_add_right _ _) zero
    refine ⟨h.1,?_⟩
    change _=encode w (PermissionCompanion.first ⟨k,hk⟩)
    simpa [PermissionCompanion.first,Fin.ext_iff] using h.2
  | succ r=>
    have prior:=old_pos n (r+1) k (by omega) hk
    simp only [Nat.succ_sub_one] at prior
    have top:= (earlier _ prior.1).trans (congrArg (encode w) (state_at c r n (by omega)))
    have ht:output w z (r*(n+1)+n)+w≤d:=room_before _ _ _ _ prior.1
    simp only [stage,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    cases k with
    | zero=>
      have h:=PermissionCompanionCell.effect w _ _ _ d m ht input zz
      refine ⟨h.1,h.2 _ _ 0 top (raw 0) zero⟩
    | succ k=>
      simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      have hs:output w z (r*(n+1)+k)+w≤d:=room_before _ _ _ _ prior.2
      have earlier':=(earlier _ prior.2).trans (congrArg (encode w) (state_at c r k (by omega)))
      have h:=PermissionCompanionCell.effect w _ _ _ d m ht input hs
      exact ⟨h.1,h.2 _ _ _ top (raw ⟨k+1,hk⟩) earlier'⟩

theorem sweep {w n:ℕ} (c:Fin (n+1)→Word w) (u z count:ℕ) (m:ℤ→Bool)
    (fits:u+w*(n+1)≤z) (raw:∀i:Fin (n+1),view m (u+w*i.val) w=encode w (c i)) (zero:view m z w=encode w 0):
    let m':=rows 0 m ((List.range count).flatMap (indexed w n u z))
    (∀j:ℕ,j<z+w → m' j=m j) ∧ ∀s,s<count → view m' (output w z s) w=encode w (stateWord c s):=by
  induction count with
  | zero=>simp [rows]
  | succ t ih=>
    let m0:=rows 0 m ((List.range t).flatMap (indexed w n u z))
    let e:=n+1
    let r:=t/e
    let k:=t%e
    have mod_:k<e:=Nat.mod_lt _ (by omega)
    have which:r*e+k=t:=by simpa only [r,k,Nat.mul_comm r e] using Nat.div_add_mod t e
    have ready':∀i:Fin e,view m0 (u+w*i.val) w=encode w (c i):=by
      intro i;apply (below_view m m0 (z+w) _ w ih.1 ?_).trans (raw i)
      have h:=Nat.mul_le_mul_left w i.isLt;rw [Nat.mul_succ] at h;have y:u+w*e≤z:=fits;omega
    obtain ⟨keep,computed⟩:=next_cell c u z r k mod_ m0 fits ready' ((below_view m m0 _ z w ih.1 le_rfl).trans zero)
      (fun j hj=>ih.2 j (by rwa [←which]))
    rw [which] at keep computed
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(keep j (hj.trans_le (Nat.le_add_right _ _))).trans (ih.1 j hj),?_⟩
    intro s hs;by_cases h:s=t
    · subst s;exact computed
    · have small:s<t:=by omega
      exact (below_view m0 _ (base w z t) _ w keep (room_before _ _ _ _ small)).trans (ih.2 s small)

#print axioms next_cell
#print axioms sweep
end Paper7.PermissionCompanionStates
