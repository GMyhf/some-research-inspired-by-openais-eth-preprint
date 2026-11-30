import J8R64ActualHigh
import J9R20SameFileHighAnchors

/-! The public `p_t+1` J8 roster on one retained physical layout.
Only the source table changes with the signs. The public modes and
selected address indices are fixed before any sign word is supplied. -/

namespace J9R20SameFile
open scoped Polynomial Classical BigOperators
open Polynomial P11FullPacking J6R9Recursive J6R10Repack J6R9PacketScopes J6R9PacketChild
open J6ActiveRun J6R12Blueprint J6R11Blueprint J6R12Integral J1PPrinted
open NativeProbeRing J8Physical J8EndToEnd J8J9Grouped DyadicProbeCompiler
open J6R14SpecializedBox J9R17AllPins J9R13PhysicalTables LiteralPortCompiler
open J9R15FrozenErasurePhysical

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 9500000
local instance (priority := 10000) arbitraryFullRosterPageEquality (a b : ℕ) :
    DecidableEq (Page a b (Fin 64)) := fun x y => Classical.propDecidable (x=y)

variable {R S V : Type} {U : V→Type}
variable [Fintype R] [Fintype S] [Fintype V] [(v:V)→Fintype (U v)]
variable (size C b : ℕ) (f : ℤ[X]) (ell created : ℕ)
local notation "a" => stepA (Nat.clog 2 size) 0
local notation "L" => ((2:ℕ)^a)
local notation "M" => Fintype.card (Wire R)
local notation "S₀" => printedParams (f:=f) (ell:=ell) size
local notation "∆" => sourceDelta size
variable (d : Layout (Page (stepA (Nat.clog 2 size) 0) b (Fin 64)) R S V (Fin 64) U ((2:ℕ)^(stepA (Nat.clog 2 size) 0)))
variable (F : OldTables d)
local notation "ROOT" => orientedRootCall d f ell created F
variable (ha : 0<stepA (Nat.clog 2 size) 0) (hu : 0<stepU (Nat.clog 2 size) 0)
  (huM : stepU (Nat.clog 2 size) 0≤Fintype.card (Wire R))
local notation "i₀" => (Fin.mk 0 ha : Fin a)
local notation "CENTER" => fun sign => extremeCenter S₀ (ROOT sign) ha hu huM
local notation "p₀" => registerPrecision S₀ (ROOT (fun _=>false)) (CENTER (fun _=>false))
local notation "W" => J9PrintedSchedule.probeCount M L
variable (ready : ∀ sign, Ready (printedParams (f:=f) (ell:=ell) size) (sourceDelta size)
  (orientedRootCall d f ell created F sign))
variable (hf : f.Monic)

section Sample
variable (Q : PhysicalPacking (orientedNetwork d) (stepA (Nat.clog 2 size) 0) (Fin 64))

/-- Use the same source recursive children on a specified binary lift.
The legal singleton is entirely public and transported before execution. -/
def publicFullWordObservation
    (sign : S→Bool) (adr : Fin f.natDegree→Bool) (η : PublicMenu Q.mask i₀ p₀) :
    Box f ell p₀ :=
  J8R59.wordCompleted (size:=size) (c:=ROOT sign)
    (exactSeatSelector S₀ ∆ (ROOT sign) Q) (ready sign) (CENTER sign) adr
    ((actual_extreme_address_type size b f ell created d F Q
      ha hu huM ready sign).mpr η) hf

/-- At the original printed binary lift this is literally the original
retained-completed reply, not only a numerically equal auxiliary estimate. -/
theorem public_full_word_is_printed
    (sign : S→Bool) (z : Fin W) (η : PublicMenu Q.mask i₀ p₀) :
    publicFullWordObservation size b f ell created d F ha hu huM ready hf Q sign
      (chosenRep f.natDegree W (ready (fun _=>false)).fit z) η =
      publicHighObservation size b f ell created d F Q ha hu huM ready hf sign z η := by
  unfold publicFullWordObservation publicHighObservation
  let r := ROOT sign
  let t := CENTER sign
  let sel := exactSeatSelector S₀ ∆ r Q
  let β : LiteralMenu sel (ready sign) t :=
    (actual_extreme_address_type size b f ell created d F Q ha hu huM ready sign).mpr η
  let adr := chosenRep f.natDegree W (ready (fun _=>false)).fit z
  have heq : adr = chosenRep f.natDegree W (ready sign).fit z := rfl
  exact J8R59.word_completed_agrees_on_original_address (size:=size) (c:=r)
    sel (ready sign) t adr β z hf heq

set_option maxHeartbeats 12000000 in
theorem public_full_word_projection
    (cfg : RootBounds size C f) (stable : ∀ sign, Stable size C (ROOT sign))
    (hF : 0<f.natDegree) [Fact (Irreducible (residuePoly f))]
    (sign : S→Bool) (adr : Fin f.natDegree→Bool) (η : PublicMenu Q.mask i₀ p₀) :
    publicFullWordObservation size b f ell created d F ha hu huM ready hf Q sign adr η =
      actualProjection Q i₀ (centerNonzero (CENTER sign))
        (extremeCenter_index S₀ ∆ (ROOT sign) (ready sign) ha hu huM) p₀
        (J8R59.wordNode (size:=size) (c:=ROOT sign) (CENTER sign) adr)
        (orientedEntryFile d f ell created F sign) hf η.val := by
  unfold publicFullWordObservation
  let r := ROOT sign
  let t := CENTER sign
  let sel := exactSeatSelector S₀ ∆ r Q
  let P := packing sel (ready sign)
  let i' := centerIndex (ready sign) t
  let z₀ := J8R59.wordNode (size:=size) (c:=r) t adr
  let hNZ := centerNonzero t
  let hv := extremeCenter_index S₀ ∆ r (ready sign) ha hu huM
  have htQ : P=Q := exactSeatSelector_at_root S₀ ∆ r Q (ready sign)
  have hti : i'=i₀ := Fin.ext hv
  rw [J8R59.word_completed_is_actual_projection (size:=size) (c:=r) sel (ready sign) t adr _ cfg (stable sign) hf hF]
  letI := r.host.finiteEdge
  letI := r.host.finiteRow
  letI := r.host.finiteCol
  have transport : ∀ (P' : PhysicalPacking (orientedNetwork d) a (Fin 64)) (j : Fin a),
      P'=Q → j=i₀ → ∀ (hjs : padicValInt 2 t.val=j.val)
      (eq : PublicMenu P'.mask j p₀ = PublicMenu Q.mask i₀ p₀),
      actualProjection P' j hNZ hjs p₀ z₀ (orientedEntryFile d f ell created F sign) hf
        (eq.mpr η).val =
      actualProjection Q i₀ hNZ hv p₀ z₀ (orientedEntryFile d f ell created F sign) hf η.val := by
    intro P' j samePack sameIndex hjs eq
    subst P' j
    rfl
  exact transport P i' htQ hti rfl
    (actual_extreme_address_type size b f ell created d F Q ha hu huM ready sign)

end Sample

variable (mask : MaskFamily (stepA (Nat.clog 2 size) 0) b (Fin 64))
variable (wordsR : R→Fin (stepA (Nat.clog 2 size) 0)→Fin 64)
  (wordsC : S⊕V→Fin (stepA (Nat.clog 2 size) 0)→Fin 64)
variable (hC : ∀ w : Wire R, physicalCell mask (d.seat w) = declaredCell (orientedNetwork d) wordsR wordsC w)
variable (hB : Nat.card (Cell (Fin (stepA (Nat.clog 2 size) 0)) (Fin 64)) *
  (b*((2:ℕ)^(stepA (Nat.clog 2 size) 0))) ≤ 3*Nat.card (Wire R))
local notation "Q₀" => seatedParentPacking d mask wordsR wordsC hC hB

set_option maxHeartbeats 20000000 in
/-- §14.3 at the literal native precision `p₀`. A public choice of
singleton is made before the binary roster, selected address indices,
and all sign inputs. The same decoder returns both the exact first
coefficient and the entire sign word. -/
theorem same_public_full_roster_decodes_all_signs
    (cfg : RootBounds size C f)
    (stable : ∀ sign, Stable size C (ROOT sign))
    (hF : 0<f.natDegree) (hℓ : 0<ell) (hCreated : 0<created)
    [Fact (Irreducible (residuePoly f))]
    (e : EndpointSeating d) (he : Even L) (hL : 3≤L)
    (hr : ∀ w : Wire R, rowGroup mask i₀ (d.seat w)=d.rowLabel w.1)
    (hc : ∀ w : Wire R, colGroup mask i₀ (d.seat w)=actualColLabel d w)
    (off : ∀ s, d.rowLabel (pinWire d s).1≠d.pinLabel s)
    (sat : ∀ g v, ∃ x, satisfied (F g v) x=true)
    (hCube : L^3≤M) (capacity : L*Fintype.card (Page a b (Fin 64))≤3*M)
    (birthBudget : created≤M) :
    ∃ hp : 0<p₀, ∃ _ : p₀+1≤W,
    ∃ mode : Orders d → PublicMenu mask i₀ p₀,
      (∀ w, (mode w).val.support.card=1) ∧
      Fintype.card (Orders d × Fin (p₀+1))=Fintype.card S*(p₀+1) ∧
      ∀ (B : J8R59.Roster f (Fin W))
        (pick : Fin (p₀+1) ↪ Fin W) (sign : S→Bool),
      let obs (w : Orders d) := readRational p₀ f hf (by
        letI : DecidableEq (Fin 64) := fun x y => Classical.propDecidable (x=y)
        letI : DecidableEq (Page a b (Fin 64)) := fun x y => Classical.propDecidable (x=y)
        exact clear d (anchor d w.1) w.2)
        (J8R64.highFirstFromBoxes p₀ hp f ell hℓ (pick.trans B) (fun j =>
          publicFullWordObservation size b f ell created d F ha hu huM ready hf Q₀ sign
            (B (pick j)) (mode w)))
      (∀ w, obs w = J9R18Compiled.firstCoefficient d e he F (anchor d w.1) w.2 sign) ∧
      publicAllPinDecoder d e he F obs=sign := by
  let fixed : S→Bool := fun _=>false
  have hp : 0<p₀ := register_positive (ready fixed) (CENTER fixed)
  have hMenu : p₀+1≤W := by
    have fit := J8R64.actual_printed_root_full_precision_fits cfg (ROOT fixed) (CENTER fixed)
      rfl birthBudget huM
    simpa only [Fintype.card_fin] using fit
  have hP : 10*M≤p₀ :=
    native_register_precision_ge_tenM created a M (stepU (Nat.clog 2 size) 0)
      (CENTER fixed).val ha
  let mode (w : Orders d) : PublicMenu mask i₀ p₀ :=
    publicAnchoredMenu d mask i₀ hr hc (anchor d w.1) (off _)
      ⟨w.2.val, all_physical_orders_legal d he (by positivity) M p₀ hCube hP _ w.2⟩
  refine ⟨hp,hMenu,mode,fun w=>public_anchored_support d mask i₀ hr hc _ _ _,?_,?_⟩
  · rw [Fintype.card_prod,moment_orders_count,Fintype.card_fin]
  intro B pick sign
  dsimp only
  let idx := Fintype.equivFin (Wire R)
  let obs (w : Orders d) : ℚ := readRational p₀ f hf (by
    letI : DecidableEq (Fin 64) := fun x y => Classical.propDecidable (x=y)
    letI : DecidableEq (Page a b (Fin 64)) := fun x y => Classical.propDecidable (x=y)
    exact clear d (anchor d w.1) w.2)
    (J8R64.highFirstFromBoxes p₀ hp f ell hℓ (pick.trans B) (fun j =>
      publicFullWordObservation size b f ell created d F ha hu huM ready hf Q₀ sign
        (B (pick j)) (mode w)))
  change (∀ w, obs w = J9R18Compiled.firstCoefficient d e he F (anchor d w.1) w.2 sign) ∧
    publicAllPinDecoder d e he F obs=sign
  have lowL : 2<L := by omega
  let pageFinite : Fintype (Page a b (Fin 64)) := inferInstance
  letI : DecidableEq (Fin 64) := fun x y=>Classical.propDecidable (x=y)
  letI : Fintype (Page a b (Fin 64)) := pageFinite
  letI : DecidableEq (Page a b (Fin 64)) := fun x y=>Classical.propDecidable (x=y)
  have hCoeff (w : Orders d) : obs w =
      physicalCoeff d e he (anchor d w.1) F sign (fun _ _ _ _=>0) w.2 (fun _=>0) := by
    let s := anchor d w.1
    let n := w.2
    have hon := all_physical_orders_legal d he (by positivity) M p₀ hCube hP s n
    let recv (j : Fin (p₀+1)) : Box f ell p₀ :=
      publicFullWordObservation size b f ell created d F ha hu huM ready hf Q₀ sign
        (B (pick j)) (mode w)
    have read := J8R64.full_precision_signed_first_from_grouped_boxes d e he lowL a rfl s (off s)
      idx hCube capacity F sign
      (fun g v rr k => (genuineBase d a g v rr k).divX) (fun _ _ _ _=>0) n
      (fun x => (genuineCross d a p₀ n.val he lowL s x).divX) (fun _=>0)
      p₀ ell hp hP hℓ f hf hF (pick.trans B) recv
    apply read
    intro j
    let addr := B (pick j)
    have receipt := public_full_word_projection size C b f ell created d F
      ha hu huM ready hf Q₀ cfg stable hF sign addr (mode w)
    have bound := seated_actual_children_high_observation d mask wordsR wordsC hC hB i₀
      rfl hr hc (centerNonzero (CENTER sign))
      (extremeCenter_index S₀ ∆ (ROOT sign) (ready sign) ha hu huM)
      e he lowL p₀ ell created f hf hp hCreated hF hℓ s (off s) n hon F sign idx addr
    exact receipt.trans bound
  refine ⟨?_,publicAllPinDecoder_exact d e he hL F sign off sat obs hCoeff⟩
  intro w
  exact (hCoeff w).trans ((J9R18Compiled.firstCoefficient_exact d e he F
    (anchor d w.1) w.2 sign (fun _ _ _ _=>0) (fun _=>0)).symm)

#print axioms publicFullWordObservation
#print axioms public_full_word_is_printed
#print axioms public_full_word_projection
#print axioms same_public_full_roster_decodes_all_signs

end
end J9R20SameFile

