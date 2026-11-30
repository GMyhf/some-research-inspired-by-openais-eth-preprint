import Paper7.AlgebraPermissionGaussianStage

/-! These intermediate memories are the successive physical row
executions. Survival and parity are read from the actual first-hit
scan even when the input bank and scratch start with arbitrary bits. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionGaussianStageStatus
open NativeBinary WordSimulation.MultiTape Interpreter Flat
  PermissionGaussianOffsets PermissionGaussianStage PermissionGaussianPivotPhase PermissionGaussianPivotTable

abbrev pivots (k N n s:ℕ) (m:ℤ→Bool):=rows 0 m (scan k N n s)
abbrev switched (k N n s:ℕ) (m:ℤ→Bool):=rows 0 (pivots k N n s m) (PermissionGaussianStage.swap k N n s)
abbrev updated (k N n s one:ℕ) (m:ℤ→Bool):=rows 0 (switched k N n s m) (commit k N n s one)
abbrev final_ (k N n s one:ℕ) (m:ℤ→Bool):=rows 0 (updated k N n s one m) (schur k N n s)

theorem executed (k N n s one:ℕ) (m:ℤ→Bool):
    rows 0 m (PermissionGaussianStage.code_ k N n s one)=final_ k N n s one m:=by
  simp only [PermissionGaussianStage.code_,rows_append]

theorem scanned (k N n s:ℕ) (dim:n+1≤N) (m:ℤ→Bool):
    ∀i:ℕ,i<scan_ (k+1) N s → pivots k N n s m i=m i:=
  PermissionGaussianScanKeep.keep (k+1) (scan_ (k+1) N s) (n+1) (column (k+1) n s) (col_fit (k+1) N n s dim) m

theorem transposed (k N n s:ℕ) (m:ℤ→Bool):
    ∀i:ℕ,i<swap_ (k+1) N s → switched k N n s m i=pivots k N n s m i:=
  PermissionGaussianTables.swap_before _ _ _ _ _ _

theorem written (k N n s:ℕ) (dim:n+1≤N) (b:ℤ→Bool):
    ∀i:ℕ,i<matrix (k+1) (s+stride (k+1) N) → rows 0 b (schur k N n s) i=b i:=
  PermissionGaussianTables.schur_before _ _ _ _ _ ((swapped_fit (k+1) s dim).trans
    (by unfold matrix;omega)) b

theorem facts (k N n s one:ℕ) (dim:n+1≤N) (ho:one+(k+1)≤s) (m:ℤ→Bool):
    let w:=k+1;let c:=scan_ w N s;let a:=swap_ w N s;let d:=s+stride w N
    let p:=pivots k N n s m;let q:=switched k N n s m;let b:=updated k N n s one m
    let R:=final_ k N n s one m;let good:=m (live w s) && p (prefix_ w c (n+1))
    (∀i:ℕ,i<d → b i=q i) ∧ (∀i:ℕ,i<c → R i=m i) ∧
      R (live w d)=good ∧ R (odd w d)=PermissionGaussianCommit.toggle (m (odd w s)) (p (flags w c (n+1))) ∧
      view R d w=(if good then view q a w else view m one w):=by
  let w:=k+1;let c:=scan_ w N s;let a:=swap_ w N s;let d:=s+stride w N
  let p:=pivots k N n s m;let q:=switched k N n s m;let b:=updated k N n s one m;let R:=final_ k N n s one m
  have ca:c≤a:=swap_low ..
  have ad:a<d:=step_low ..
  have sc:matrix w s≤c:=scan_low ..
  have fw:flags w c (n+1)+(n+1)≤a:=flags_fit w s dim
  have ps:=scanned k N n s dim m
  have qs:=transposed k N n s m
  have qp (i:ℕ) (hi:i<a):q i=p i:=qs i hi
  have bounds:=room w N n s dim
  have low (i:ℕ) (hi:i<c):q i=m i:=(qs i (hi.trans_le ca)).trans (ps i hi)
  have sl:live w s<c:=by unfold live matrix at *;omega
  have so:odd w s<c:=by unfold odd matrix at *;omega
  have onec:one+w≤c:=by unfold matrix at sc;omega
  have orig (j:ℕ) (hj:j<d):b j=q j:=(PermissionGaussianCommit.result w s _ _ a one d q bounds.2.2 bounds.2.1 bounds.1 (by omega)).1 j hj
  obtain ⟨_,flag,sign,den⟩:=PermissionGaussianCommit.result w s (prefix_ w c (n+1)) (flags w c (n+1)) a one d q
    bounds.2.2 bounds.2.1 bounds.1 (by omega)
  have first:flags w c (n+1)<a:=by omega
  have found:prefix_ w c (n+1)<a:=by unfold flags at first;omega
  have fl:b (live w d)=(m (live w s) && p (prefix_ w c (n+1))):=by rw [show b (live w d)=_ from flag,low _ sl,qp _ found]
  have sg:b (odd w d)=PermissionGaussianCommit.toggle (m (odd w s)) (p (flags w c (n+1))):=by
    rw [show b (odd w d)=_ from sign,low _ so,qp _ first]
  have de:view b d w=(if m (live w s) && p (prefix_ w c (n+1)) then view q a w else view m one w):=by
    rw [show view b d w=_ from den,low _ sl,qp _ found,below_view m q c one w low onec]
  have last_ (j:ℕ) (hj:j<matrix w d):R j=b j:=written k N n s dim b j hj
  have dd:d+w≤matrix w d:=by unfold matrix;omega
  have pre (i:ℕ) (hi:i<c):R i=m i:=(last_ i (by omega)).trans ((orig i (by omega)).trans (low i hi))
  exact ⟨orig,pre,
    (last_ (live w d) (by unfold live matrix;omega)).trans fl,(last_ (odd w d) (by unfold odd matrix;omega)).trans sg,
    (below_view b R (matrix w d) d w last_ dd).trans de⟩

#print axioms executed
#print axioms facts
end Paper7.PermissionGaussianStageStatus
