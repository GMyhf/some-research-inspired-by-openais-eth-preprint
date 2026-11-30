import T2ModeMachineBranchSeed
import T2ModeMachineVisitSweepCombined

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files NativeBinary
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open SharpETH.Compact.T2ModeMachine (groups groups_pos)

structure BranchEvaluation where
  src : BranchInput
  positive : 0 < src.n
  semantic : Nat → Coeff (src.n+1)

def BranchEvaluation.packed (k : Nat) (a : BranchEvaluation) : PackedBranch :=
  ⟨a.src.q,a.src.n,groups a.src.n,groups_pos a.positive,a.src.K k,a.semantic⟩

theorem BranchEvaluation.seed_bytes (k : Nat) (a : BranchEvaluation) :
    (branchMeasuredSeed k a.src).initial = (a.packed k).fold.state 0 := by
  unfold ScheduleSeed.initial FoldInput.state FoldInput.acc
  rw [Finset.sum_range_zero]
  rfl

theorem BranchEvaluation.measured_seed (k : Nat) :
    Computes (BranchInput.file ∘ BranchEvaluation.src)
      (fun a => (a.packed k).fold.state 0) := by
  apply ((actual_branch_seed k).reindex BranchEvaluation.src).congr
  intro a
  exact a.seed_bytes k

theorem BranchEvaluation.finished_word (k : Nat) :
    Prints (fun a : BranchEvaluation => (a.packed k).fold.state (a.packed k).fold.N)
      (fun a => encode (a.src.n+1) ((a.packed k).fold.acc (a.packed k).fold.N)) :=
  (copy (fun a : BranchEvaluation => (a.packed k).fold.state (a.packed k).fold.N)).second.second

/-- Compose the exact measured seed, complete packed scan, and final
scalar extraction. Factored resource statements for these ordinary
components can be composed by FileCall.executed; neither intermediate
tape is advice. -/
theorem BranchEvaluation.ordinary_components (k : Nat) :
    Computes (BranchInput.file ∘ BranchEvaluation.src)
      (fun a => (a.packed k).fold.state 0) ∧
    Prints (fun a : BranchEvaluation => (a.packed k).fold.state (a.packed k).fold.N)
      (fun a => encode (a.src.n+1) ((a.packed k).fold.acc (a.packed k).fold.N)) :=
  ⟨measured_seed k, finished_word k⟩

#print axioms BranchEvaluation.seed_bytes
#print axioms BranchEvaluation.measured_seed
#print axioms BranchEvaluation.finished_word
#print axioms BranchEvaluation.ordinary_components

/-- The exact branch input, measured initialization, all packed modes,
and scalar output are one fixed ordinary machine, conditional only on
supplying the true paid legal-mode evaluator. -/
theorem BranchEvaluation.charged_branch (k : Nat) (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ z : Fin Z.k, ∃ I i A e B b C d F f G g O u : Nat,
      ∀ (a : BranchEvaluation) (T W : Nat),
        let s := (a.packed k).sweep
        (∀ j (h : j < s.fold.N),
          let x := s.entrance j h
          x.z.accepts → ∃ t ≤ T, NativeDfsControl.FileCall.Returns D o
            (Fields.word x.z.env) (Fields.word x.z.countReply) t W) →
        let L := (s.fold.state 0).length
        let M := G*(L+2)^g
        let P := A*(L+2)^e
        let Q := B*(M+1)^b
        let R := C*(M+(L+1)+1)^d
        let S := F*(L+1)^f
        let init := I*(a.src.file.length+1)^i
        let last := O*(L+1)^u
        ∃ t ≤ init+1+(S+s.fold.N*(116*(L+1)+28*(P+1+R+Q+T)))+1+last,
          NativeDfsControl.FileCall.Returns Z z (Fields.word a.src.file)
            (Fields.word (encode (a.src.n+1) (s.fold.acc s.fold.N))) t
            (max (max init (S+16*(max P (R+(Q+W))))) last) := by
  obtain ⟨I0,i0,I,i,seed⟩ := BranchEvaluation.measured_seed k
  obtain ⟨D0,d0,A,e,B,b,C,d,F,f,G,g,sweep⟩ := actual_sweep_charged D o
  obtain ⟨O0,o0,O,u,last⟩ := (BranchEvaluation.finished_word k).computes
  let Z0 := call I0 i0 D0
  let z0 := Preparation.slot i0 d0
  refine ⟨call Z0 z0 O0,Preparation.slot z0 o0,I,i,A,e,B,b,C,d,F,f,G,g,O,u,?_⟩
  intro a T W s h
  dsimp only
  obtain ⟨ti,hi,ri⟩ := seed a
  obtain ⟨ts,hs,rs⟩ := sweep s T W h
  obtain ⟨tout,ho,ro⟩ := last a
  rw [fixed_state_length] at ho ro
  obtain ⟨tr,hr,rr⟩ := NativeDfsControl.FileCall.executed I0 i0 D0 d0
    _ _ _ _ _ _ _ ri rs
  obtain ⟨tz,hz,rz⟩ := NativeDfsControl.FileCall.executed Z0 z0 O0 o0
    _ _ _ _ _ _ _ rr ro
  refine ⟨tz,?_,rz⟩
  dsimp only [Function.comp_apply] at hi
  change tout ≤ O*((s.fold.state 0).length+1)^u at ho
  omega

#print axioms BranchEvaluation.charged_branch
end SharpETH.Compact.ModeTraversal