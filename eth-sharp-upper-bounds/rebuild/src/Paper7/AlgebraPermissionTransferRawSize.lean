import Paper7.AlgebraPermissionTransferPacked
import Paper7.AlgebraPermissionTransferReadBudget

/-! Count all bits in the raw interpolation arithmetic source. The
bound includes the unary parameters, every padded sample coordinate,
the target vector, and all the supplied returned words. -/
namespace Paper7.PermissionTransferRawSize
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionTransferTables PermissionTransferGramOriginal PermissionGaussianCapacity PermissionTransferReadBudget

def source (r c b:ℕ) (A:ℕ→ℕ→ℤ) (V Y:ℕ→ℤ):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:3≤252) ![r,c,b] (PermissionTransferInput.file (precision c b+1) r c A V Y)

theorem length (r c b:ℕ) (A:ℕ→ℕ→ℤ) (V Y:ℕ→ℤ):
    (source r c b A V Y).1=(r+c+b+(precision c b+1)*(r*c+c+r)+1)*8:=by
  simp [source,RawFamily.binarySource,FlattenedInput.encode,RawFamily.file,RawFamily.header,PermissionTransferInput.length,
    PermissionTransferInput.marker,PermissionTransferInput.replies,PermissionTransferInput.target];ring

theorem sizes (h:ℕ):nrow h≤(h+3)^3 ∧ ncol h≤(h+3)^3 ∧ bits h≤100*(h+3)^3 ∧ precision (ncol h) (bits h)+1≤205*((h+3)^3)^2:=by
  let L:=(h+3)^3
  have r:nrow h≤L:=by rw [PermissionTransferSolver.nrows];exact Nat.pow_le_pow_left (by omega) _
  have c:ncol h≤L:=(PermissionTransferSolver.ncols h).le.trans (Nat.choose_le_pow ..)
  have b:bits h≤100*L:=by
    unfold bits budget;dsimp [L] at r ⊢;nlinarith only [r,Nat.zero_le h,Nat.zero_le (h^2),Nat.zero_le (h^3)]
  have bc:bits h+ncol h≤101*L:=by omega
  have prod:ncol h*(bits h+ncol h)≤L*(101*L):=Nat.mul_le_mul c bc
  have lp:0<L:=by unfold L;positivity
  refine ⟨r,c,b,?_⟩
  change 2*(ncol h*(bits h+ncol h))+2+1≤205*L^2
  nlinarith only [prod,one_le_pow₀ (show 1≤L by omega) (n:=2)]

theorem bound (h:ℕ) (A:ℕ→ℕ→ℤ) (V Y:ℕ→ℤ):
    (source (nrow h) (ncol h) (bits h) A V Y).1≤6000*(h+3)^12:=by
  let L:=(h+3)^3;let r:=nrow h;let c:=ncol h;let b:=bits h;let w:=precision c b+1
  obtain ⟨rr,cc,bb,ww⟩:=sizes h
  change r≤L at rr;change c≤L at cc;change b≤100*L at bb;change w≤205*L^2 at ww
  have lp:1≤L:=by change 0<(h+3)^3;positivity
  have ll:L≤L*L:=Nat.le_mul_of_pos_left L lp
  have rc:r*c≤L*L:=Nat.mul_le_mul rr cc
  have sum_:r*c+c+r≤3*L^2:=by nlinarith only [rc,rr,cc,ll]
  have payload:w*(r*c+c+r)≤(205*L^2)*(3*L^2):=Nat.mul_le_mul ww sum_
  have L4: L≤L^4:=by simpa only [pow_one] using Nat.pow_le_pow_right lp (show 1≤4 by decide)
  rw [length]
  change (r+c+b+w*(r*c+c+r)+1)*8≤_
  have scaling:(h+3)^12=L^4:=by unfold L;ring
  rw [scaling]
  nlinarith only [rr,cc,bb,payload,L4,lp]

#print axioms length
#print axioms bound
end Paper7.PermissionTransferRawSize
