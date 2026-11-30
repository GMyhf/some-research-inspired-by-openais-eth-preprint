import Paper7.AlgebraPermissionExposedUsed
import Paper7.AlgebraPermissionExposedCramer

/-! The grid is indexed by the original number of occurrences, even
when the declared list contains unused variables. Empty clauses and
constant cores are decidable without any oracle query. -/
namespace Paper7.PermissionExposedOriginalBudget
open DefinitionalCNF CNFCloning PermissionExposedUsed PermissionExposedGeometry PermissionTransferRank
  PermissionExposedOriginal ExposureSeats
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V)
local notation "G" => trimmed F
local notation "h" => Fintype.card (Position F)
local notation "d" => Fintype.card (Position G)
local notation "K" => 3*(2^131072+2*PermissionUniversalLinearSize.constant)

omit [Fintype V] in
theorem same_count:d=h:=(Fintype.card_congr (places F)).symm
omit [Fintype V] in
theorem grid_size:Fintype.card (Sample d)=(h+1)^3:=by
  rw [same_count,(PermissionTransferRank.sizes h).1]
theorem constants (nonempty_:[]∉F) (noEdges:h=0):F=[] ∧ Fintype.card {x:V→Bool // Holds F x}=2^Fintype.card V:=by
  have length:=positive_clauses F nonempty_
  have nil:F=[]:=List.length_eq_zero_iff.mp (by omega)
  constructor
  · exact nil
  · subst F
    let eq:{x:V→Bool // Holds ([]:CNF V) x}≃(V→Bool):={
      toFun:=Subtype.val
      invFun:=fun x=>⟨x,by simp [Holds]⟩
      left_inv:=fun _=>rfl
      right_inv:=fun _=>rfl }
    rw [Fintype.card_congr eq,Fintype.card_fun,Fintype.card_bool]

theorem original_core (noEmpty:[]∉F) (u:Sample d):
    let Q:=query G u
    Fintype.card (PermissionClauseSubdivision.Var G (lettersOf G u).length)+Q.length+2*Fintype.card (Position Q)≤36*h^2+4*h:=by
  let len:=(lettersOf G u).length
  have sz:=PermissionClauseSubdivision.size G (path G u)
  have count:=PermissionClauseDegrees.ports G (path G u)
  have usedVars:=used_count F
  have nonempty_:=positive_clauses F noEmpty
  have word:len≤6*d:=PermissionClausePath.length u.1 u.2.1 u.2.2
  dsimp only;rw [count,sz.1,sz.2]
  have total:(trimmed F).length≤h:=(length_ F).le.trans nonempty_
  have de:d=h:=same_count F
  have product:d*len≤6*h^2:=calc
    d*len≤d*(6*d):=Nat.mul_le_mul_left _ word
    _ = 6*h^2:=by rw [de];ring
  change Fintype.card (Used F)+d*len+((trimmed F).length+d*len)+2*((2*len+1)*d)≤_
  nlinarith only [product,usedVars,total,de]

theorem original_linear (noEmpty:[]∉F) (positive:0<h) (u:Sample d):
    Fintype.card (SourceSeats.Seat (k (query G u)+2) 64 (b (query G u)))≤K*(36*h^2+6*h):=by
  have seats:=quadratic G u
  apply seats.trans;apply Nat.mul_le_mul_left
  have de:d=h:=same_count F
  have square:d^2=h^2:=congrArg (fun a:ℕ=>a^2) de
  have v:=used_count F;have clauses:(trimmed F).length≤h:=(length_ F).le.trans (positive_clauses F noEmpty);omega

omit [Fintype V] in
theorem geometries (bounded:∀v,Fintype.card (Fiber F v)≤3) (three:∀C∈F,C.length≤3) (u:Sample d):
    Nonempty (Geometry (query G u)):=geometry G (fun v=>(degree F v).le.trans (bounded v.val)) (width F three) u

set_option maxHeartbeats 1800000 in
theorem restored (g:∀u:Sample d,Geometry (query G u)) (pol:∀u:Sample d,Units (g u).slot→Bool) (n p H dt:ℕ):
    ((∑u:Sample d,PermissionTransferCramer.num d u*PermissionExposedRun.value (query G u) (g u) (pol u) n p H dt)/
      PermissionTransferCramer.den d)*2^Fintype.card (Unused F)=(Fintype.card {x:V→Bool // Holds F x}:ℤ):=by
  rw [PermissionExposedCramer.exact_division G (used F) g pol n p H dt]
  have c:=congrArg (fun z:ℕ=>(z:ℤ)) (PermissionExposedUsed.count F)
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at c
  have same (A:Type) (a b:Fintype A):@Fintype.card A a=@Fintype.card A b:=by rw [Subsingleton.elim a b]
  exact (congrArg (fun z:ℕ=>(z:ℤ)*2^Fintype.card (Unused F)) (same _ (solutionsFintype G) (Subtype.fintype (Holds G)))).trans (c.symm.trans (congrArg (fun z:ℕ=>(z:ℤ)) (same _ (Subtype.fintype (Holds F)) (solutionsFintype F))))

#print axioms original_core
#print axioms original_linear
#print axioms restored
end Paper7.PermissionExposedOriginalBudget
