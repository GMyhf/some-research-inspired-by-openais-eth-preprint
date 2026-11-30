import T2TannerBasisCombined01
import ClauseTannerBasisAxisDecode
import ClauseBasisLive

namespace SharpETH.GeneralSender.ClauseBank

open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask size)
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode ETHSharpOuter.BinaryLocal ETHSharpOuter.BinaryWalsh
open ETHSharpOuter.ETHSharpWalsh.Cayley ETHSharpOuter.ETHSharpWalsh.WalshExistence

private theorem basis_source_pos {k : Nat} (s : BasisPrelude k) : 0<s.witness.leaf.B k := by
  unfold TannerLeaf.B certifiedB occurrenceCap
  positivity

/-- The original shortened-check axis, reindexed to the actual measured row order. -/
def BasisPrelude.selectedRow {k : Nat} (s : BasisPrelude k) (j : Fin s.job.count) :
    Rows s.witness.leaf.m (s.witness.leaf.B k) :=
  (basisAxis s.witness.leaf.m (s.witness.leaf.B k)).symm j

def BasisPrelude.selectedCoefficient {k : Nat} (s : BasisPrelude k) (j : Fin s.job.count)
    (i : Fin s.job.m) : Bool :=
  let m := s.witness.leaf.m
  let B := s.witness.leaf.B k
  selectedChecks m B s.witness.leaf.property.2 (basis_source_pos s)
    (shiftAt (dimension m B) (degree m B) s.witness.graphRank)
    (matrixAt (localRows m B) (degree m B) s.witness.localRank) (s.selectedRow j) i

private theorem basisMaskZero (w : Nat) : mask w 0 = List.replicate w false := by
  apply List.ext_getElem
  · simp [size]
  · intro i hq hr
    simp only [mask, NativeBinary.low_digits, List.getElem_ofFn,
      List.getElem_replicate, Nat.zero_testBit]

theorem actual_basis_coefficient {k : Nat} (s : BasisPrelude k)
    (j : Fin s.job.count) (i : Fin s.job.m) :
    (s.job.row j).bitAt i = s.selectedCoefficient j i := by
  let m := s.witness.leaf.m
  let B := s.witness.leaf.B k
  let g := s.witness.graphRank
  let l := s.witness.localRank
  have gf : g < 2^(degree m B*dimension m B) := s.witness.builtGraph
  have lf : l < 2^(localRows m B*degree m B) := s.witness.builtLocal
  have jm : basisAxis m B (s.selectedRow j) = j := (basisAxis m B).apply_symm_apply j
  cases e : s.selectedRow j with
  | inl a =>
    rcases a with ⟨v,r⟩
    have ji : (basisAxis m B (.inl (v,r))).val = j.val := by rw [← e,jm]
    have rowFit : j.val<s.job.half := by
      rw [←ji,basis_axis_left_index]
      exact (oneSideAxis m B (v,r)).isLt
    have dec : ((s.job.atRow j).reduced/s.job.t,(s.job.atRow j).reduced%s.job.t) = (cubeNumber v,r.val) := by
      simpa only [AllRowsInput.atRow,MeasuredRowIndex.reduced,withinSide,BasisPrelude.job,
        AllRowsInput.half,ji] using decode_left_axis m B v r
    have col : (s.job.row j).atColumn i =
        selectedRightColumn m B s.witness.leaf.property.2 (basis_source_pos s) 0 l v r i := by
      simp only [BasisRowJob.atColumn,AllRowsInput.row,AllRowsInput.vertex,
        AllRowsInput.side,BasisSide.out,if_pos rowFit,s.job.graphSize,←basisMaskZero,
        selectedRightColumn]
      have hv : (s.job.atRow j).reduced / s.job.t = cubeNumber v :=
        congrArg Prod.fst dec
      have hr : (s.job.atRow j).reduced % s.job.t = r.val :=
        congrArg Prod.snd dec
      congr 1 <;> first | rfl | exact Fin.ext hr | exact heq_of_eq (Fin.ext hr) |
        exact congrArg (mask _) hv
    unfold BasisRowJob.bitAt
    rw [col, BasisPrelude.selectedCoefficient,e]
    exact selectedLeftColumn_agrees m B s.witness.leaf.property.2 (basis_source_pos s) g l lf v r i
  | inr a =>
    rcases a with ⟨v,r⟩
    have ji : (basisAxis m B (.inr (v,r))).val = j.val := by rw [←e,jm]
    have rowFit : ¬ j.val<s.job.half := by
      rw [←ji,basis_axis_right_index]
      change ¬ basisOneSide m B+(oneSideAxis m B (v,r)).val<basisOneSide m B
      omega
    have dec : ((s.job.atRow j).reduced/s.job.t,(s.job.atRow j).reduced%s.job.t) = (cubeNumber v,r.val) := by
      simpa only [AllRowsInput.atRow,MeasuredRowIndex.reduced,withinSide,BasisPrelude.job,
        AllRowsInput.half,ji] using decode_right_axis m B v r
    have col : (s.job.row j).atColumn i =
        selectedRightColumn m B s.witness.leaf.property.2 (basis_source_pos s) g l v r i := by
      simp only [BasisRowJob.atColumn,AllRowsInput.row,AllRowsInput.vertex,
        AllRowsInput.side,BasisSide.out,if_neg rowFit,
        selectedRightColumn]
      have hv : (s.job.atRow j).reduced / s.job.t = cubeNumber v :=
        congrArg Prod.fst dec
      have hr : (s.job.atRow j).reduced % s.job.t = r.val :=
        congrArg Prod.snd dec
      congr 1 <;> first | rfl | exact Fin.ext hr | exact heq_of_eq (Fin.ext hr) |
        exact congrArg (mask _) hv
    unfold BasisRowJob.bitAt
    rw [col,BasisPrelude.selectedCoefficient,e]
    exact selectedRightColumn_agrees m B s.witness.leaf.property.2 (basis_source_pos s) g l gf lf v r i

theorem actual_basis_exact_digits {k : Nat} (s : BasisPrelude k) :
    (List.range s.job.count).flatMap s.job.emit =
      exactBasisBank s.addr s.job.count s.job.m s.selectedCoefficient := by
  exact exact_basis_bank_if s.job s.selectedCoefficient (actual_basis_coefficient s)

#print axioms actual_basis_coefficient
#print axioms actual_basis_exact_digits
end SharpETH.GeneralSender.ClauseBank




namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open NativeDfsLeaf.MaskFile (mask)

/-- Byte-exact agreement of uncompressed basis serialization with the already
verified score/count receiver's digits. Both include every doubled column. -/
theorem exactBasisBank_receiver {k q : Nat} (s : BankContext k)
    (cap : 2*s.clauses.length ≤ 2^(s.w+1)) (coef : Fin q → BooleanRow s) :
    exactBasisBank s.w q s.clauses.length coef =
      serialInput s.rankWord (s.basisFrames cap (List.ofFn coef)) := by
  unfold exactBasisBank BankContext.basisFrames
  simp only [serialInput,List.map_map]
  apply congrArg rowBank
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  change rowBank (List.ofFn (fun i : Fin s.clauses.length =>
      mask (s.w+1) (2*i.val+(coef j i).toNat))) =
    rowBank (List.map s.code (List.ofFn (s.basisDigit cap (coef j))))
  rw [List.map_ofFn]
  rfl

#print axioms exactBasisBank_receiver
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode

/-- The installed first-rank selector's result implements the same shortened
rows as the pure original definition, not a substitute code with only an
analogous distance property. -/
theorem launcher_coefficient_positiveRows {k : Nat} (s : BasisLauncher k)
    (j : Fin s.prep.job.count) (i : Fin s.prep.job.m) :
    s.prep.selectedCoefficient j i =
      positiveRows s.leaf.m (s.leaf.B k) s.leaf.property.2
        (by unfold TannerLeaf.B certifiedB occurrenceCap; positivity) (s.prep.selectedRow j) i := rfl

theorem launcher_result_original_basis {k : Nat} (s : BasisLauncher k) :
    s.result =
      pair (tally (s.leaf.B k)) (exactBasisBank s.addr s.prep.job.count s.leaf.m
        (fun j i=>positiveRows s.leaf.m (s.leaf.B k) s.leaf.property.2
          (by unfold TannerLeaf.B certifiedB occurrenceCap; positivity) (s.prep.selectedRow j) i)) := by
  unfold BasisLauncher.result
  rw [actual_basis_exact_digits s.prep]
  exact congrArg (pair (tally (s.leaf.B k)))
    (congrArg (exactBasisBank s.addr s.prep.job.count s.leaf.m)
      (funext (fun j=>funext (fun i=>launcher_coefficient_positiveRows s j i))))

#print axioms launcher_coefficient_positiveRows
#print axioms launcher_result_original_basis
end SharpETH.GeneralSender.ClauseBank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files

theorem exactBasisBank_congr {q a a' m m' : Nat}
    (f : Fin q → Fin m → Bool) (g : Fin q → Fin m' → Bool)
    (A : a=a') (M : m=m') (V : ∀ j i, f j i = g j (Fin.cast M i)) :
    exactBasisBank a q m f = exactBasisBank a' q m' g := by
  subst a'
  subst m'
  have E : f=g := funext (fun j=>funext (V j))
  rw [E]

/-- Wire equality needed by the literal scorer. Any chosen row order must
transport the same source coefficients; no new machine or rank data is
introduced by this proof-side relational assertion. -/
theorem generated_basis_payload_matches {k : Nat}
    (l : BasisLauncher k) (s : MeasuredHistory k)
    (A : l.addr=s.table.w) (M : l.prep.job.m=s.table.clauses.length)
    (B : l.leaf.B k=s.B)
    (coef : Fin l.prep.job.count → BooleanRow s.table)
    (V : ∀ j i, l.prep.selectedCoefficient j i=coef j (Fin.cast M i)) :
    l.result = basisPayload s (s.table.basisFrames s.cap (List.ofFn coef)) := by
  unfold BasisLauncher.result basisPayload
  rw [B,actual_basis_exact_digits l.prep]
  apply congrArg (pair (tally s.B))
  exact (exactBasisBank_congr _ _ A M V).trans
    (exactBasisBank_receiver s.table s.cap coef)

#print axioms exactBasisBank_congr
#print axioms generated_basis_payload_matches
end SharpETH.GeneralSender.ClauseBank
namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open ETHSharpOuter.BinaryCodeParams ETHSharpOuter.BinaryCode

/-- Measured source only, two actual ranked searches, then every column of
the original shortened homogeneous basis, in the receiver's order. -/
theorem actual_canonical_original_basis (k : Nat) :
    ∃ D : Decider, ∃ d : Fin D.k, ∀ s : BasisLauncher k, ∃ t W : Nat,
      FileCall.Returns D d (Fields.word s.raw)
        (Fields.word
          (pair (tally (s.leaf.B k)) (exactBasisBank s.addr s.prep.job.count s.leaf.m
            (fun j i => positiveRows s.leaf.m (s.leaf.B k) s.leaf.property.2
              (by unfold TannerLeaf.B certifiedB occurrenceCap; positivity)
              (s.prep.selectedRow j) i)))) t W := by
  obtain ⟨D,d,run⟩ := actual_canonical_basis_launcher k
  refine ⟨D,d,?_⟩
  intro s
  obtain ⟨t,W,done⟩ := run s
  rw [launcher_result_original_basis] at done
  exact ⟨t,W,done⟩

#print axioms actual_canonical_original_basis
end SharpETH.GeneralSender.ClauseBank




