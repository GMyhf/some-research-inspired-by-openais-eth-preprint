import Paper7.AlgebraPermissionPlantedPhysical
import Paper7.AlgebraPermissionCoreAdaptive

/-! On one fixed physical input subcube, every supplied endpoint instance
has its own frozen encoding. Over this encoding the complete parity matrix
and the decision slice retain their precise multiplicities. -/
namespace Paper7.PermissionCoreConsequences
open Finset CycleCompletion CopyCuts PermissionProbeTranscript PermissionPhysicalSecret PermissionSecretSurvivors
  PermissionBundleFrame PermissionCoreFamily PermissionCorePhysical PermissionCoreSigns PermissionSecretTour PermissionRepairVertices
open scoped Classical BigOperators

variable {N K:ℕ} {O I X:Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  (P:Program (Edge N) K O) (z:Spanning (Fin N)) (root:Fin N) (R:Finset (Fin N)) (a d:R)
  (f:Family (I:=I) P (hist P z) root R a d) (J:Finset (Arc X)) (s t:X)

omit [DecidableEq I] in
theorem encode (large:10000≤N) (size:R.card=N/1000) (ad:a≠d) (pure:∀v∈R,v∉avoided (hist P z).1 z)
    (degr:∀x,PermissionPureVertices.degree J x≤3) (n:Fintype.card X≤N/4000) :
    ∃b:Internal (hist P z).1 R→Bool,∀sig:I→Bool→Bool,
      countCNF root (f.input sig b)=count (banned J) s t*∏i,((sig i false).toNat+(sig i true).toNat) := by
  obtain ⟨b,eq⟩:=PermissionPlantedPhysical.realize (hist P z).1 z large R a d ad size pure J s t degr n
  exact ⟨b,fun sig=>by rw [f.models,eq]⟩

variable {input:(I→Bool→Bool)→Port N K→Bool} (C:ℕ)
  (models:∀sig,countCNF root (input sig)=C*∏i,((sig i false).toNat+(sig i true).toNat))

include models in
omit [DecidableEq I] in
theorem recover : countCNF root (input (fun _ b=>!b))=C := by rw [models];simp

include models in
theorem multiplicity (δ:I→Bool) {r:ℕ} (x y:DecisionMinor.Slice I r) :
    countCNF root (input (SwitchRank.signs δ (DecisionMinor.bits x) (DecisionMinor.bits y)))=if x=y then C else 0 := by
  rw [models]
  change C*DecisionMinor.number δ (DecisionMinor.bits x) (DecisionMinor.bits y)=_
  rw [DecisionMinor.identity];split <;> simp

include models in
theorem positive (pos:0<C) (δ:I→Bool) {r:ℕ} (x y:DecisionMinor.Slice I r) :
    0<countCNF root (input (SwitchRank.signs δ (DecisionMinor.bits x) (DecisionMinor.bits y))) ↔ x=y := by
  rw [multiplicity root C models];split <;> simp_all

include models in
omit [DecidableEq I] in
theorem parity {F:Type} [Field F] (two:(2:F)=0) (odd:Odd C) (δ:I→Bool) :
    (fun x y:I→Bool=>(countCNF root (input (SwitchRank.signs δ x y)):F))=(1:Matrix (I→Bool) (I→Bool) F) := by
  obtain ⟨k,hk⟩:=odd
  have unit:(C:F)=1:=by rw [hk];push_cast;rw [two];simp
  ext x y
  rw [Matrix.one_apply,models,Nat.cast_mul,unit,one_mul,SwitchRank.count_residue δ x y two]

include models in
theorem determinant {F:Type} [Field F] (two:(2:F)=0) (odd:Odd C) (δ:I→Bool) :
    Matrix.det (fun x y:I→Bool=>(countCNF root (input (SwitchRank.signs δ x y)):F))=1 := by
  rw [parity root C models two odd δ,Matrix.det_one]

#print axioms encode
#print axioms recover
#print axioms multiplicity
#print axioms positive
#print axioms determinant
end Paper7.PermissionCoreConsequences
