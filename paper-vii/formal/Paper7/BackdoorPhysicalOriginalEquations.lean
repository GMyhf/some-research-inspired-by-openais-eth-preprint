import Paper7.BackdoorPhysicalOriginalCount
import Paper7.BackdoorCountNormalize
import Paper7.QuadraticVerifierSelectedCount
import Paper7.NormalBarrierDegreeRecognition

namespace Paper7.QuadraticVerifier.BackdoorCount.OriginalCut
open Explicit Combined SharedCircuit TruthCNF SelectedIndex CircuitLanguages CircuitLanguages.Preparation NativeDfsControl ReductionLanguages

def point (U:Support n):X n:=fun i=>if i∈U then 1 else 0
theorem point_ones (y:X n):point (ones y)=y:=by
  funext i;rcases field_zero_or_one (y i) with h|h <;>simp [point,h]

variable {w g:ℕ} (p:Program (Gate (Fin w)) g) (o:Fin g) (c:Fin g→Bool)
abbrev Rows {g:ℕ} (w:ℕ) (c:Fin g→Bool):=BackdoorCount.Input (w+SelectedIndex.count c) (SelectedIndex.count c+1)
def samples (j:Fin (SelectedIndex.count c+1)) (U:Support (w+SelectedIndex.count c)):F:=SelectedIndex.equation p o c j (point U)
def coefficients (j:Fin (SelectedIndex.count c+1)):=NormalBarrier.anf (samples p o c j)
def Canonical (L:Rows w c):Prop:=∀j,(L j).Nodup ∧ Backdoor.coeff (supports L) j=coefficients p o c j

theorem exist_rows:∃L:Rows w c,Canonical p o c L:=by
  classical
  let terms:=fun j=>Finset.univ.filter (fun U=>coefficients p o c j U≠0)
  let L:Rows w c:=fun j=>(terms j).toList
  refine ⟨L,?_⟩;intro j;refine ⟨Finset.nodup_toList _,?_⟩;funext U
  rcases field_zero_or_one (coefficients p o c j U) with h|h <;>simp [L,Backdoor.coeff,supports,terms,h]

theorem equation_value (L:Rows w c) (canonical:Canonical p o c L) (j:Fin (SelectedIndex.count c+1)) (y:X (w+SelectedIndex.count c)):
    sparseEval (L j) y=SelectedIndex.equation p o c j y:=by
  rw [normalized_anf L j (canonical j).1,(canonical j).2,coefficients,NormalBarrier.DegreeRecognition.involution,samples,point_ones]

def acceptedEquiv (L:Rows w c) (canon:Canonical p o c L):↥(accepted L) ≃ {x:Fin w→Bool // p.run (Gate.value x) o=true}:=
  let z:↥(accepted L) ≃ Selected.solutions p o c:=
    {toFun:=fun y=>⟨(assignment c).symm y.val,(SelectedCount.raw_zero p o c y.val).mp (fun j=>(equation_value p o c L canon j y.val).symm.trans ((mem_accepted L y.val).mp y.property j))⟩
     invFun:=fun x=>⟨assignment c x.val,(mem_accepted L _).mpr (fun j=>(equation_value p o c L canon j _).trans ((all_zero p o c x.val).mpr x.property j))⟩
     left_inv:=fun y=>Subtype.ext ((assignment c).apply_symm_apply y.val)
     right_inv:=fun x=>Subtype.ext ((assignment c).symm_apply_apply x.val)}
  z.trans (Selected.solutionEquiv p o c)

noncomputable def countInputs:=Nat.card {x:Fin w→Bool // p.run (Gate.value x) o=true}
theorem accepted_count (L:Rows w c) (canon:Canonical p o c L):(accepted L).card=countInputs p o:=by
  have q:=Nat.card_congr (acceptedEquiv p o c L canon);rwa [Nat.card_eq_fintype_card,Fintype.card_coe] at q

def QuadraticLeaves (B:Support (w+SelectedIndex.count c)):Prop:=
  ∀j z,z⊆B → NormalBarrier.degreeAtMost 2 (Backdoor.branch (coefficients p o c j) B z)
theorem allowed_iff (L:Rows w c) (canon:Canonical p o c L) (B:Support (w+SelectedIndex.count c)):
    Low L B ↔ QuadraticLeaves p o c B:=by
  rw [Explicit.Original.branches];unfold Explicit.Original.QuadraticBranches QuadraticLeaves
  simp only [(canon _).2]

noncomputable def resultBits (ok:Bool):List Bool:=
  if ok then true::BitStream.low (w+SelectedIndex.count c+1) (countInputs p o) [] else [false]
theorem output (L:Rows w c) (canon:Canonical p o c L) (st:Bool):response L st=resultBits p o c st:=by
  unfold response resultBits answer;rw [accepted_count p o c L canon]

end Paper7.QuadraticVerifier.BackdoorCount.OriginalCut
#print axioms Paper7.QuadraticVerifier.BackdoorCount.OriginalCut.accepted_count
#print axioms Paper7.QuadraticVerifier.BackdoorCount.OriginalCut.allowed_iff

