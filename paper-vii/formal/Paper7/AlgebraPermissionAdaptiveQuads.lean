import Paper7.AlgebraPermissionQuadSchedule
import Paper7.AlgebraPermissionConditionalLayout

/-! Returned physical layouts, the fixed transcript, both-owner rejection
and one simultaneous mark assignment, with any fixed optional core removed. -/

namespace Paper7.PermissionAdaptiveQuads

open Finset Filter TwoPrinted HeavyWords TwoSchedule RouteBias CopyCuts PhysicalCells
  PermissionBundleFrame PermissionProbeTranscript PermissionSecretTour PermissionSecretThreshold
  PermissionPhysicalSecret PermissionSecretSurvivors PermissionEligiblePins PermissionRetainedQuads
open scoped BigOperators Classical Topology

variable {N u v : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {root : Fin N} {seed : Pins N→Bool}

local instance (N : ℕ) : Nonempty (Fin (printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

omit [Nonempty A] in
theorem coordinate_bound (g : Layouts u v A root seed) (lg : 500000≤Nat.clog 2 N)
    (large : 2≤N) (many : 22≤Fintype.card A) (main : MainLoad g)
    (Δ : ℕ) (room : 2*(cellCount v)^2*Δ≤wires root seed) (coll : Collision g Δ) :
    Fintype.card (Option (Coordinates u v)) ≤ 17+8*Nat.clog 2 N := by
  have arc : 0<Fintype.card (Edge N) := by
    rw [edge_card];exact Nat.mul_pos (by omega) (by omega)
  letI := Fintype.card_pos_iff.mp arc
  letI : Nonempty (CNFCloning.Position (Host root seed)) := ⟨inPos root seed (Classical.arbitrary _)⟩
  have dense : 2*OrdinaryPermissions.lengthSum (Host root seed) ≤ 19*PhysicalCells.P (N:=N) (K:=printedK N) :=
    PhysicalCells.printed_density root seed (show 200000≤Nat.clog 2 N by omega)
  have mw := PrintedWidths.occupied_width (by omega : 2≤Fintype.card A) (mainCell g) main
  have dw := PrintedWidths.occupied_width (A:=Fin 64) (M:=wires root seed) (by decide)
    (liveCell g) (by simpa only [Fintype.card_fin] using live_load g Δ room coll)
  have m := PrintedWidths.log_width large (w:=u+1) (mw.trans (by omega))
  have w : wires root seed = OrdinaryPermissions.lengthSum (Host root seed)*2 := by
    rw [wires,Fintype.card_prod,Fintype.card_bool,positions]
  have d := PrintedWidths.log_width large (w:=v+1) (dw.trans (by rw [w];omega))
  simp only [Fintype.card_option,Coordinates,Fintype.card_sum,Fintype.card_fin]
  omega

def Valid (g : Layouts u v A root seed) : Prop :=
  MainLoad g ∧ ∃ Δ, 2*(cellCount v)^2*Δ≤wires root seed ∧ Collision g Δ

theorem ordinary (many : 22≤Fintype.card A) (lg : 500000≤Nat.clog 2 N) (large : 40≤N)
    (sched : ∀ q, q≤17+8*Nat.clog 2 N → TwoSchedule.threshold q≤N/20)
    (P : Program (Edge N) (printedK N) (Layouts u v A root seed))
    (reads : ∀ x, scale*(domain (inspect P blank x).1).card ≤ N*(N-1)*printedK N)
    (valid : ∀ x, Valid (inspect P blank x).2) :
    ∃ z : CycleCompletion.Spanning (Fin N), let hist := online P blank (law (physical N) z)
      PermissionPureVertices.beta*(avoided hist.1 z).card≤9*N ∧
      (∀ target : Edge N→Bool, inspect P blank (cube hist.1 target)=hist ∧
        ∀ e∉closed hist.1, (∀ j, cube hist.1 target (e,j)=true) ↔ target e=true) ∧
      (∀ core : Finset (Fin N), 1000*core.card≤N →
        let S := eligible (physical N) hist.1 (avoided hist.1 z ∪ core)
        let fit : 6*(N/20)≤N := by omega
        ∃ U : Fin (u+1)→Finset A, ∃ V : Fin (v+1)→Finset (Fin 64),
        ∃ σ : Equiv.Perm (Fin N), ∃ marks : Fin (N/20)→PairRounding.Option (Fin (printedK N)),
          N/20 ≤ 2*(retained SixPorts.physical S fit σ marks).card ∧ ∀ q,
          (margin (N/20) (width q):ℚ) ≤ |signed SixPorts.physical S
            (cut (mainOwner hist.2) (appendixOwner hist.2) U V) fit σ marks q| ∧
          N ≤ 102400000*margin (N/20) (width q)*(width q).sqrt) := by
  obtain ⟨z,_,reserve,_,_,same,mass⟩ := PermissionSecretSurvivors.ordinary P (PrintedWidths.positive_copies _) (by omega) reads
  let hist := online P blank (law (physical N) z)
  have vgood := valid (cube hist.1 (fun _=>true))
  have eq := congrArg Prod.snd (same (fun _=>true)).1
  change Valid ((inspect P blank (cube (online P blank (law (physical N) z)).1 (fun _=>true))).2) at vgood
  rw [eq] at vgood
  obtain ⟨hm,Δ,hr,hc⟩ := vgood
  have widthCount := coordinate_bound hist.2 lg (by omega) many hm Δ hr hc
  have positive (q : Coordinates u v) : 0<width q ∧ width q≤Fintype.card (Option (Coordinates u v)) := by
    have v := route q
    rw [Fintype.card_option]
    omega
  refine ⟨z,reserve,same,fun core hcore=>?_⟩
  let S := eligible (physical N) hist.1 (avoided hist.1 z ∪ core)
  have good : 99*Fintype.card (Ports N)<100*S.card := mass core hcore
  letI : Nonempty S := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe];omega)
  obtain ⟨U,V,b,cap,cov⟩ := PermissionConditionalLayout.conditional hist.2 lg (by omega) many hm Δ hr hc S good.le
  obtain ⟨σ,marks,size,each⟩ := PermissionQuadSchedule.attain SixPorts.physical S b
    (cut (mainOwner hist.2) (appendixOwner hist.2) U V) width large
    (sched _ widthCount) positive good.le cap cov
  exact ⟨U,V,σ,marks,size,each⟩

#print axioms coordinate_bound
#print axioms ordinary

end Paper7.PermissionAdaptiveQuads
