import Paper7.AlgebraPermissionExposedScheduledSigned

/-! A polynomial common byte envelope for all original h-grid queries
is obtained from their literal counts, padded host sizes and actual
header widths. It includes every sign, unary arity and pointer. -/
namespace Paper7.PermissionExposedSheetBudget
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedTrimmedRecords PermissionExposedPathLetters PermissionExposedSignedSerializer PermissionExposedSampleSizes
  PermissionExposedScheduledSigned PermissionUniversalLinearSize
  WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical

def base0 (A:ℕ):=64*(A+1)*(A+1)
def coeff:=3*(2^131072+2*PermissionUniversalLinearSize.constant)
def topN (A:ℕ):=base0 A+coeff*base0 A
def bytes (A:ℕ):=let t:=topN A;let w:=2*t+1;3*w+1+t+t*(w+2)
def boundT (a:Term d):=
  let s:=a.plus (.constant 1);let b:=((Term.constant 64).times s).times s
  let t:=b.plus ((Term.constant coeff).times b);let w:=((Term.constant 2).times t).plus (.constant 1)
  ((((Term.constant 3).times w).plus (.constant 1)).plus t).plus (t.times (w.plus (.constant 2)))
theorem evaluated (a:Term d) (v:Fin d→ℕ):(boundT a).eval v=bytes (a.eval v):=by
  simp only [boundT,bytes,topN,base0,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem fits {n:ℕ} (F:CNF (Fin n)) (A x y z:ℕ)
    (nv:n≤A) (m:F.length≤A) (h:total F≤A) (xx:x≤A) (yy:y≤A) (zz:z≤A):
    (sheet F x y z).length≤bytes A:=by
  let k:=length x y z;let H:=total F;let B:=base0 A;let G:=formula F x y z
  let s:=namesCount F k;let rows:=G.length;let H':=total G
  let u:=fillers G;let Q:=target F x y z u;let t:=topN A;let w:=2*t+1
  have vb:Fintype.card (Used F)≤n:=by simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i:Fin n=>i∈Set.range (owner F))
  have kk:k≤6*A:=by dsimp [k,PermissionExposedPathLetters.length];omega
  have hk:H*k≤A*(6*A):=Nat.mul_le_mul h kk
  have vsize:s=Fintype.card (Used F)+H*k:=vars ..
  have rsize:rows=F.length+H*k:=row_count ..
  have hsize:H'=(2*k+1)*H:=occurrences ..
  have size_:s+rows+2*H'+2≤B:=by
    change _≤64*(A+1)*(A+1)
    nlinarith only [hk,vsize,rsize,hsize,vb,nv,m,h]
  have vB:s≤B:=by omega
  have rB:rows≤B:=by omega
  have hB:H'≤B:=by omega
  have mass:=PermissionExposedGeometry.linear G
  rw [PermissionExposedGeometry.mass_eq] at mass
  change PermissionExposedRun.total G≤coeff*(Fintype.card (Fin _)+G.length+2*Fintype.card (Position G)+2) at mass
  rw [Fintype.card_fin,measured] at mass
  change PermissionExposedRun.total G≤coeff*(s+rows+2*H'+2) at mass
  have seats:PermissionExposedRun.total G≤coeff*B:=mass.trans (Nat.mul_le_mul_left _ size_)
  have ub:u≤coeff*B:=(Nat.sub_le _ _).trans ((Nat.div_le_self _ _).trans seats)
  have lim:t=B+coeff*B:=rfl
  have Qc:Q.length=rows+u:=(PermissionExposedNamedFile.size G u).1
  have Qt:total Q=H'+u:=(PermissionExposedNamedFile.size G u).2
  have N:s+u≤t:=by omega
  have C:Q.length≤t:=by omega
  have P:total Q≤t:=by omega
  have width_:PermissionIndexedFile.width (s+u) Q.length≤w:=(Nat.clog_le_iff_le_pow (by decide)).mpr
    ((show s+u+Q.length+1≤w by dsimp [w];omega).trans Nat.lt_two_pow_self.le)
  have length_:=PermissionIndexedFile.length Q
  change (sheet F x y z).length=3*PermissionIndexedFile.width (s+u) Q.length+1+Q.length+total Q*(PermissionIndexedFile.width (s+u) Q.length+2) at length_
  have big:=Nat.mul_le_mul P (Nat.add_le_add_right width_ 2)
  change (sheet F x y z).length≤3*w+1+t+t*(w+2)
  omega

#print axioms fits
end Paper7.PermissionExposedSheetBudget
