import Paper7.AlgebraPermissionGaussianStagePivot

/-! One actual surviving full-table round satisfies the recursive
integer Bareiss invariant, including its new exact denominator and
accumulated sign, on the same RAM. -/
set_option maxHeartbeats 1900000
namespace Paper7.PermissionGaussianAdvance
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat
  PermissionGaussianMinors PermissionGaussianRun PermissionGaussianStep PermissionGaussianWidth
  PermissionGaussianOffsets PermissionGaussianStage PermissionGaussianTables PermissionGaussianStageStatus
  PermissionGaussianRectangle PermissionGaussianPivotPhase PermissionGaussianPivotTable
  PermissionGaussianStagePivot PermissionGaussianPhysicalCells

theorem advance (W N n s one:ℕ) (dim:n+1≤N) (ho:one+(bits W+1)≤s) (m:ℤ→Bool)
    (V:Table (n+1)) (den:ℤ) (nz:den≠0) (safe_:Safe W (n+1) V den)
    (src:Holds (bits W+1) (matrix (bits W+1) s) m (get V))
    (old:view m s (bits W+1)=encode (bits W+1) (den:Word (bits W+1))) (act:m (live (bits W+1) s)=true)
    (r:Fin (n+1)) (pick:pivotRow (get V)=some r):
    let w:=bits W+1;let d:=s+stride w N;let B:=moved (get V) r;let R:=final_ (bits W) N n s one m
    Holds w (matrix w d) R (step B den) ∧ view R d w=encode w (B 0 0:Word w) ∧
      R (live w d)=true ∧ R (odd w d)=PermissionGaussianCommit.toggle (m (odd w s)) (decide (r=0)):=by
  let k:=bits W;let w:=k+1;let d:=s+stride w N;let c:=scan_ w N s;let a:=swap_ w N s
  let A:=get V;let B:=moved A r
  let p:=pivots k N n s m;let q:=switched k N n s m;let b:=updated k N n s one m;let R:=final_ k N n s one m
  have max_:W<k:=by unfold k bits;omega
  have size (i:Fin (n+1)):(A i 0).natAbs<2^k:=limit (safe_.2.1 i 0) max_
  have selected:=picked k N n s dim A m size src
  have present:p (prefix_ w c (n+1))=true:=selected.1.trans (by simp [A,pick])
  have first:p (flags w c (n+1))=decide (r=0):=by
    have h:=selected.2 (0:Fin (n+1));simpa only [Fin.val_zero,Nat.add_zero,A,pick,Option.some.injEq] using h
  have actual:Holds w a q B:=switch_ k N n s dim A m size src r pick
  obtain ⟨kept,lower,flag,par,word⟩:=facts k N n s one dim ho m
  have saved (i:ℕ) (hi:i<d):b i=q i:=kept i hi
  have movedFit:a+w*((n+1)*(n+1))≤d:=swapped_fit w s dim
  have movedIn:Holds w a b B:=fun i j=>(below_view q b d _ w saved ((bounded i.isLt j.isLt w a).trans movedFit)).trans (actual i j)
  have cap_:matrix w s≤c:=scan_low ..
  have f:a<d:=step_low ..
  have ca:c≤a:=swap_low ..
  have dc:s+w≤c:=by unfold matrix at cap_;omega
  have fromOriginal (i:ℕ) (hi:i<c):b i=m i:=
    (saved i (by omega)).trans ((transposed k N n s m i (hi.trans_le ca)).trans (scanned k N n s dim m i hi))
  have denWord:view b s w=encode w (den:Word w):=(below_view m b c s w fromOriginal dc).trans old
  have dest:d≤matrix w d:=by unfold matrix;omega
  have fits:=safe_.2.2 r pick
  have array:Holds w (matrix w d) R (step B den):=PermissionGaussianTypedSchur.stepped k a s (matrix w d) B den b
    (movedFit.trans dest) (by omega) movedIn denWord nz (limit safe_.1 max_)
    (fun i j=>⟨(fits.1 i j).1,limit (fits.1 i j).2 (by unfold k bits;omega)⟩)
  change R (live w d)=(m (live w s) && p (prefix_ w c (n+1))) at flag
  change R (odd w d)=PermissionGaussianCommit.toggle (m (odd w s)) (p (flags w c (n+1))) at par
  change view R d w=(if m (live w s) && p (prefix_ w c (n+1)) then view q a w else view m one w) at word
  rw [act,present] at flag word
  exact ⟨array,word.trans (pivot_word w a B q actual),flag,par.trans (congrArg (PermissionGaussianCommit.toggle _) first)⟩

#print axioms advance
end Paper7.PermissionGaussianAdvance
