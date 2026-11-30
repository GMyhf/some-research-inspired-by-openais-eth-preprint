import Paper7.NativeMonicHornerState
import Paper7.AlgebraPermissionCompanionCell
import Paper7.AlgebraPermissionCompanionScatter

namespace Paper7.NativeMonicHorner
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def cellBase (w d k:ℕ):=d+PermissionCompanionCell.gap w*k
def cellOut (w d k:ℕ):=PermissionCompanionCell.result w (cellBase w d k)
def cellRows (w n coeff acc z d k:ℕ):List Row:=
  PermissionCompanionCell.runCell w (acc+w*n) (coeff+w*k)
    (if k=0 then z else acc+w*(k-1)) (cellBase w d k)
def cells (w n coeff acc z d count:ℕ):List Row:=
  (List.range count).flatMap (cellRows w n coeff acc z d)

theorem cell_before (w d i j:ℕ) (lt:i<j):cellOut w d i+w≤cellBase w d j:=by
  have h:=(PermissionCompanionCell.room w (cellBase w d i)).2.2
  have p:=Nat.mul_le_mul_left (PermissionCompanionCell.gap w) lt
  rw [Nat.mul_succ] at p
  dsimp only [cellOut,cellBase] at *
  omega

theorem cell_computed (w n coeff acc z d k:ℕ) (hk:k<n+1) (m:ℤ→Bool)
    (c a:Fin (n+1)→ℤ) (v:ℤ)
    (cf:coeff+w*(n+1)≤d) (af:acc+w*(n+1)≤d) (zf:z+w≤d)
    (cb:∀i:Fin (n+1),view m (coeff+w*i.val) w=encode w (c i:Word w))
    (ab:∀i:Fin (n+1),view m (acc+w*i.val) w=encode w (a i:Word w))
    (zb:view m z w=encode w (v:Word w)):
    let out:=rows 0 m (cellRows w n coeff acc z d k)
    (∀j:ℕ,j<cellBase w d k→ out j=m j) ∧
    view out (cellOut w d k) w=encode w (insert c a v ⟨k,hk⟩:Word w):=by
  have dd:d≤cellBase w d k:=Nat.le_add_right _ _
  have cp:coeff+w*k+w≤cellBase w d k:=by
    have h:=Nat.mul_le_mul_left w hk
    rw [Nat.mul_succ] at h
    omega
  have tp:acc+w*n+w≤cellBase w d k:=by rw [Nat.mul_succ] at af;omega
  cases k with
  | zero=>
    have run_:=PermissionCompanionCell.effect w _ _ _ (cellBase w d 0) m tp cp (zf.trans dd)
    simp only [cellRows,if_true,Nat.mul_zero,Nat.add_zero]
    refine ⟨run_.1,?_⟩
    exact (run_.2 (a (Fin.last n):Word w) (c 0:Word w) (v:Word w) (ab (Fin.last n)) (cb 0) zb).trans
      (congrArg (encode w) (cast_zero c a v w).symm)
  | succ k=>
    have kp:k<n:=by omega
    have sp:acc+w*k+w≤cellBase w d (k+1):=by
      have h:=Nat.mul_le_mul_left w (Nat.le_of_lt kp)
      rw [Nat.mul_succ] at af
      omega
    have run_:=PermissionCompanionCell.effect w _ _ _ (cellBase w d (k+1)) m tp cp sp
    simp only [cellRows,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    refine ⟨run_.1,?_⟩
    exact (run_.2 (a (Fin.last n):Word w) (c ⟨k+1,hk⟩:Word w) (a ⟨k,by omega⟩:Word w)
      (ab (Fin.last n)) (cb ⟨k+1,hk⟩) (ab ⟨k,by omega⟩)).trans
      (congrArg (encode w) (cast_succ c a v w ⟨k,kp⟩).symm)

theorem cells_computed (w n coeff acc z d count:ℕ) (within:count≤n+1) (m:ℤ→Bool)
    (c a:Fin (n+1)→ℤ) (v:ℤ)
    (cf:coeff+w*(n+1)≤d) (af:acc+w*(n+1)≤d) (zf:z+w≤d)
    (cb:∀i:Fin (n+1),view m (coeff+w*i.val) w=encode w (c i:Word w))
    (ab:∀i:Fin (n+1),view m (acc+w*i.val) w=encode w (a i:Word w))
    (zb:view m z w=encode w (v:Word w)):
    let out:=rows 0 m (cells w n coeff acc z d count)
    (∀j:ℕ,j<d→ out j=m j) ∧
    ∀k,(hk:k<count)→view out (cellOut w d k) w=encode w (insert c a v ⟨k,hk.trans_le within⟩:Word w):=by
  induction count with
  | zero=>simp [cells,rows]
  | succ t ih=>
    have old:=ih (by omega)
    let now:=rows 0 m (cells w n coeff acc z d t)
    have cnow:∀i:Fin (n+1),view now (coeff+w*i.val) w=encode w (c i:Word w):=by
      intro i
      apply (below_view m now d _ w old.1 ?_).trans (cb i)
      have h:=Nat.mul_le_mul_left w i.isLt
      rw [Nat.mul_succ] at h
      omega
    have anow:∀i:Fin (n+1),view now (acc+w*i.val) w=encode w (a i:Word w):=by
      intro i
      apply (below_view m now d _ w old.1 ?_).trans (ab i)
      have h:=Nat.mul_le_mul_left w i.isLt
      rw [Nat.mul_succ] at h
      omega
    have run_:=cell_computed w n coeff acc z d t (by omega) now c a v cf af zf cnow anow
      ((below_view m now d z w old.1 zf).trans zb)
    simp only [cells,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(run_.1 j (hj.trans_le (Nat.le_add_right _ _))).trans (old.1 j hj),?_⟩
    intro k hk
    by_cases same:k=t
    · subst k;exact run_.2
    · have small:k<t:=by omega
      exact (below_view now _ (cellBase w d t) _ w run_.1 (cell_before w d k t small)).trans (old.2 k small)

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.cells_computed
