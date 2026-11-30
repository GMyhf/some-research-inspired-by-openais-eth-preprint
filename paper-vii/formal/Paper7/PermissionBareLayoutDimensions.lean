import Paper7.PermissionBareLayoutFile

/-! Every coordinate of the seven-dimensional continuation is bounded
by an affine function of the single input length. Any fixed address
term therefore has an automatic fee, including all temporary cells. -/
namespace Paper7.PermissionBareLayoutFile
open PermissionBareLayoutContinuation PermissionExposedAutomaticLayout PermissionExposedRawLayoutFile
open PermissionExposedScheduleRun PermissionExposedScheduleNumbers PermissionDiagonalOrder PermissionIndexedFile
open NativeFamilyBounds WordSimulation.MultiTape CounterCode.Stmt.Emitter DefinitionalCNF
open CircuitLanguages.Preparation

def scale:ℕ:=6*(2^131072+2*PermissionUniversalLinearSize.constant)
def maxInput:Term 1:=let L:=PermissionBareHeader.lengthTerm
  L.plus ((Term.constant scale).times (((Term.constant 4).times L).plus (.constant 2)))
def budget (T:Term 7):Term 1:=feeTerm maxInput (termFee T)

theorem env_bounded {n:ℕ} (F:CNF (Fin n)) (small:n≤(write F).length) (i:Fin 7):
    env F i≤maxInput.eval (fun _=>(write F).length):=by
  let L:=(write F).length;let bound:=L+scale*(4*L+2)
  simp only [maxInput,Term.plus,Term.times_value,PermissionBareHeader.lengthTerm,Term.eval,Bin.eval]
  change env F i≤bound
  have max_:L≤bound:=Nat.le_add_right .. 
  have lim:=PermissionBareHeader.limits F
  have nrows:F.length≤L:=lim.2
  have marks:total F≤L:=by
    have id:=(PermissionExposedSourceOrdinal.total_from_file F (total F)).2 (measured F).symm
    have le:total F≤total F*(width n F.length+2):=Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [L];omega
  let s:=PermissionExposedGeometry.s F;let p:=PermissionExposedGeometry.m F
  have parameters:s+p+2≤4*L+2:=by
    change Fintype.card (Fin n)+F.length+2*Fintype.card (CNFCloning.Position F)+2≤_
    rw [Fintype.card_fin,measured];omega
  have floor:6*limit s p≤bound:=by
    change 6*((2^131072+2*PermissionUniversalLinearSize.constant)*(s+p+2))≤L+scale*(4*L+2)
    rw [←Nat.mul_assoc];exact (Nat.mul_le_mul_left scale parameters).trans (Nat.le_add_left ..)
  have both:=both_fit s p
  fin_cases i
  · exact lim.1.le.trans max_
  · exact nrows.trans max_
  · exact max_
  · exact small.trans max_
  · exact marks.trans max_
  · exact both.1.trans floor
  · exact both.2.trans floor

theorem enough {n:ℕ} (F:CNF (Fin n)) (small:n≤(write F).length) (T:Term 7):
    T.eval (env F)≤(budget T).eval (fun _=>(write F).length):=by
  rw [budget,fee_term];exact term_bound T (env F) _ (env_bounded F small)

end Paper7.PermissionBareLayoutFile
#print axioms Paper7.PermissionBareLayoutFile.enough
