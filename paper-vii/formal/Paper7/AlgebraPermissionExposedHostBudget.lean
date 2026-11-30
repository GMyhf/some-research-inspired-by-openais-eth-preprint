import Paper7.AlgebraPermissionExposedCoreFile
import Paper7.PermissionBareLayoutDimensions

/-! Every real, geometry-dependent slice length has a common
polynomial envelope over the unchanged original sample grid. The
formula used for first fit is the actual unpadded signed core. -/
namespace Paper7.PermissionExposedHostBudget
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionDiagonalOrder PermissionExposedUsed
  PermissionExposedTrimmedRecords PermissionExposedPathLetters PermissionExposedSheetBudget PermissionExposedSampleSizes
  NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical

theorem prior {s:ℕ} (G:CNF (Fin s)) (u:ℕ):(write G).length≤(write (PermissionExposedNamedFile.padded G u)).length:=by
  let D:=PermissionExposedNamedFile.padded G u
  have a:D.length=G.length+u:=(PermissionExposedNamedFile.size G u).1
  have b:total D=total G+u:=(PermissionExposedNamedFile.size G u).2
  have width_:width s G.length≤width (s+u) D.length:=Nat.clog_mono_right 2 (show s+G.length+1≤s+u+D.length+1 by omega)
  have rows_:G.length≤D.length:=by omega
  have ports_:total G≤total D:=by omega
  have product:=Nat.mul_le_mul ports_ (Nat.add_le_add_right width_ 2)
  change (write G).length≤(write D).length
  rw [PermissionIndexedFile.length,PermissionIndexedFile.length]
  change 3*width s G.length+1+G.length+total G*(width s G.length+2)≤3*width (s+u) D.length+1+D.length+total D*(width (s+u) D.length+2)
  omega

def localT (n:Term 7):Term 4:=PermissionBareLayoutFile.take_ (PermissionBareLayoutFile.budget n)
def upper (n:Term 7) (A:ℕ):=(termFee (localT n)).eval (bytes A)
def upperT (n:Term 7) (A:Term d):=feeTerm (boundT A) (termFee (localT n))
theorem upper_eval (n:Term 7) (A:Term d) (v:Fin d→ℕ):(upperT n A).eval v=upper n (A.eval v):=by rw [upperT,fee_term,evaluated];rfl
def prefixSize (n:Term 7):Term 4:=((Term.constant 2).times (localT n)).plus (.constant 1)
theorem prefix_eval (n:Term 7) (v:Fin 4→ℕ):(prefixSize n).eval v=2*(localT n).eval v+1:=by
  simp only [prefixSize,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem bound {q:ℕ} (F:CNF (Fin q)) (A x y z:ℕ) (n:Term 7) (nv:q≤A) (nr:F.length≤A) (nh:total F≤A)
    (xx:x≤A) (yy:y≤A) (zz:z≤A):
    let G:=formula F x y z;let dim:=PermissionExposedAutomaticLayout.dim G;let v:=PermissionBareLayoutContinuation.env G
    n.eval v≤(localT n).eval dim ∧ (localT n).eval dim≤upper n A:=by
  let G:=formula F x y z;let dim:=PermissionExposedAutomaticLayout.dim G
  have paid:=PermissionExposedCoreFile.source_fee F x y z
  have core_: (write G).length≤bytes A:=(prior G (fillers G)).trans (fits F A x y z nv nr nh xx yy zz)
  obtain ⟨ptr,row⟩:=PermissionBareHeader.limits G
  have dims:∀i,dim i≤bytes A:=by
    intro i;fin_cases i
    · exact ptr.le.trans core_
    · exact row.trans core_
    · exact core_
    · exact paid.trans core_
  constructor
  · have h:=PermissionBareLayoutFile.enough G paid n
    change _≤(Family.Window.term (fun _=>PermissionExposedSourceFlags.L) (PermissionBareLayoutFile.budget n)).eval dim
    rw [Family.Window.term_value];exact h
  · exact term_bound (localT n) dim (bytes A) dims

#print axioms bound
end Paper7.PermissionExposedHostBudget
