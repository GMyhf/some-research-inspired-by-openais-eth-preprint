import Paper7.AlgebraPermissionRetainedModels
import Paper7.AlgebraPermissionSubcubeFactors

/-! One true finite CNF restriction with a single analysis partition for
all coordinates of both returned layouts. Every stored property is built
from the deterministic prepass, surviving-owner law, and physical repairs. -/

namespace Paper7.PermissionAdaptiveWitness

open Finset Filter CopyCuts RouteBias HeavyWords TwoPrinted PhysicalCells TwoSchedule
  PermissionRetainedQuads PermissionSubcubeFactors PermissionBundleFrame PermissionProbeTranscript
  PermissionPhysicalSecret PermissionSecretThreshold PermissionSecretSurvivors PermissionRepairedPorts
  PermissionSelectedRepair PermissionRetainedModels
open scoped Classical BigOperators Topology

variable {N u v : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {root : Fin N} {seed : Pins N→Bool}

local instance (n:ℕ) : Nonempty (Fin (printedK n)) := Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies n)

theorem dot_bound {I Q : Type} [Fintype I] (X Y:Q→I→Bool) (δ:I→Bool) (q:Q) :
    |BangCore.dot (AnalysisSplit.vec X Y q) (BangCore.bitSign ∘ δ)|≤Fintype.card I := by
  rw [SwitchRank.dot_counts]
  have l := card_le_univ (SwitchRank.part (SwitchRank.firstOwn X Y δ q))
  have r := card_le_univ (SwitchRank.part (SwitchRank.lastOwn X Y δ q))
  apply abs_le.mpr
  constructor
  · have h : ((SwitchRank.part (SwitchRank.lastOwn X Y δ q)).card:ℚ)≤Fintype.card I := by exact_mod_cast r
    linarith only [h,Nat.cast_nonneg (α:=ℚ) (SwitchRank.part (SwitchRank.firstOwn X Y δ q)).card]
  · have h : ((SwitchRank.part (SwitchRank.firstOwn X Y δ q)).card:ℚ)≤Fintype.card I := by exact_mod_cast l
    linarith only [h,Nat.cast_nonneg (α:=ℚ) (SwitchRank.part (SwitchRank.lastOwn X Y δ q)).card]

theorem score {Q : Type} {K k : ℕ} (c : Q→Port N K→Bool) (s:Frame (Edge N) K) (D:Finset (Fin N))
    (fit:6*k≤N) (σ:Equiv.Perm (Fin N)) (marks:Fin k→PairRounding.Option (Fin K)) (q:Q) :
    let I := selected fit σ marks s D
    signed SixPorts.physical (S s D) c fit σ marks q =
      BangCore.dot (AnalysisSplit.vec
        (fun j (i:I)=>c j (pin fit σ marks i.val false))
        (fun j (i:I)=>c j (pin fit σ marks i.val true)) q)
        (BangCore.bitSign ∘ fun (i:I)=>(marks i.val).2) := by
  dsimp only
  unfold signed BangCore.dot
  rw [←sum_coe_sort]
  apply sum_congr rfl
  intro i _
  change BangCore.bitSign (marks i.val).2 *
    (PairBias.bit (c q) (pin fit σ marks i.val false) - PairBias.bit (c q) (pin fit σ marks i.val true)) =
      _ * BangCore.bitSign (marks i.val).2
  exact mul_comm .. 

structure Choice {Q O : Type} {K : ℕ} (P:Program (Edge N) K O) (hist:Frame (Edge N) K×O)
    (root:Fin N) (c:Q→Port N K→Bool) (m:Q→ℕ) where
  kept : Finset (Fin (N/20))
  many : N/20≤2*kept.card
  cube : Cube kept (Port N K)
  orientation : kept→Bool
  fixed : ∀b,inspect P blank (cube.inputs b)=hist
  models : ∀b,countCNF root (cube.inputs b)=∏i,((b i false).toNat+(b i true).toNat)
  margin : ∀q,(m q:ℚ)≤|BangCore.dot (AnalysisSplit.vec (owner cube c false) (owner cube c true) q)
    (BangCore.bitSign ∘ orientation)|

theorem ordinary (many : 22≤Fintype.card A) (lg : 500000≤Nat.clog 2 N) (large : 40≤N)
    (sched : ∀ q, q≤17+8*Nat.clog 2 N → TwoSchedule.threshold q≤N/20)
    (P : Program (Edge N) (printedK N) (Layouts u v A root seed))
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*printedK N)
    (valid : ∀ x, PermissionAdaptiveQuads.Valid (inspect P blank x).2) :
    ∃ z : CycleCompletion.Spanning (Fin N), let hist:=online P blank (law (physical N) z)
      ∀core : Finset (Fin N), 1000*core.card≤N →
      ∃ U : Fin (u+1)→Finset A, ∃ V : Fin (v+1)→Finset (Fin 64),
        Nonempty (Choice P hist root (cut (mainOwner hist.2) (appendixOwner hist.2) U V)
          (fun q=>TwoSchedule.margin (N/20) (width q))) ∧
        ∀q:Coordinates u v,N≤102400000*TwoSchedule.margin (N/20) (width q)*(width q).sqrt := by
  obtain ⟨z,small,_,quad⟩ := PermissionAdaptiveQuads.ordinary many lg large sched P reads valid
  refine ⟨z,fun core hc=>?_⟩
  obtain ⟨U,V,σ,marks,nKept,high⟩ := quad core hc
  let fit : 6*(N/20)≤N := by omega
  let s := frame P z
  let D := removed s z core
  let I := selected fit σ marks s D
  let g := (online P blank (law (physical N) z)).2
  let c := cut (mainOwner g) (appendixOwner g) U V
  obtain ⟨x,same,live,frozen,models⟩ := PermissionRetainedModels.original root P z fit σ marks core
    (PrintedWidths.positive_copies _) large small hc (le_refl _)
  let cube : Cube I (Ports N) := ⟨fun t=>pin fit σ marks t.1.val t.2,x,
    fun b t=>live b t.1 t.2,fun x' y' p h=>frozen x' y' p (fun i b=>h (i,b))⟩
  refine ⟨U,V,⟨⟨I,nKept,cube,fun i=>(marks i.val).2,same,models,fun q=>?_⟩⟩,fun q=>(high q).2⟩
  exact (high q).1.trans_eq (congrArg abs (score c s D fit σ marks q))

#print axioms dot_bound
#print axioms score
#print axioms ordinary

end Paper7.PermissionAdaptiveWitness
