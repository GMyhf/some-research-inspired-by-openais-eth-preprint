import J8R64RosterRegime
import J8R64WholeCoefficient
import J9R20SameFileHighAnchors
import J9R18CompiledReadout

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
local instance (priority := 10000) fullRosterPageEquality (a b : ℕ) :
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

variable (mask : MaskFamily (stepA (Nat.clog 2 size) 0) b (Fin 64))
variable (wordsR : R→Fin (stepA (Nat.clog 2 size) 0)→Fin 64)
  (wordsC : S⊕V→Fin (stepA (Nat.clog 2 size) 0)→Fin 64)
variable (hC : ∀ w : Wire R, physicalCell mask (d.seat w) = declaredCell (orientedNetwork d) wordsR wordsC w)
variable (hB : Nat.card (Cell (Fin (stepA (Nat.clog 2 size) 0)) (Fin 64)) *
  (b*((2:ℕ)^(stepA (Nat.clog 2 size) 0))) ≤ 3*Nat.card (Wire R))
local notation "Q₀" => seatedParentPacking d mask wordsR wordsC hC hB


/-- The original binary representatives on the entire printed root menu.
The readiness proof for the all-false word only supplies a numerical
finite-cardinality inequality; the lift itself is graph-public. -/
def fullPrintedRoster : J8R59.Roster f (Fin W) :=
  ⟨chosenRep f.natDegree W (ready (fun _=>false)).fit,
    chosenRep_injective f.natDegree W (ready (fun _=>false)).fit⟩

set_option maxHeartbeats 14000000 in
/-- There is an actual, sign-independent list indexed by all
`N(p₀+1)` pairs. Its replies use the original frozen printed packet
product, rather than an equivalent list with different probe words. -/
theorem fixed_printed_full_roster_decodes_all_signs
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
    ∃ hp : 0<p₀, ∃ pick : Fin (p₀+1) ↪ Fin W,
    ∃ mode : Orders d → PublicMenu mask i₀ p₀,
      (∀ w, (mode w).val.support.card=1) ∧
      Fintype.card (Orders d × Fin (p₀+1))=Fintype.card S*(p₀+1) ∧
      ∀ sign : S→Bool,
      let obs (w : Orders d) := readRational p₀ f hf (by
        letI : DecidableEq (Fin 64) := fun x y => Classical.propDecidable (x=y)
        letI : DecidableEq (Page a b (Fin 64)) := fun x y => Classical.propDecidable (x=y)
        exact clear d (anchor d w.1) w.2)
        (J8R64.highFirstFromBoxes p₀ hp f ell hℓ
          (pick.trans (fullPrintedRoster size b f ell created d F ready))
          (fun j => publicHighObservation size b f ell created d F Q₀ ha hu huM ready hf sign
            (pick j) (mode w)))
      (∀ w, obs w = J9R18Compiled.firstCoefficient d e he F (anchor d w.1) w.2 sign) ∧
      publicAllPinDecoder d e he F obs=sign := by
  let fixed : S→Bool := fun _=>false
  have hp : 0<p₀ := register_positive (ready fixed) (CENTER fixed)
  let r := ROOT fixed
  have hMenu := J8R64.actual_printed_root_full_precision_fits cfg r (CENTER fixed)
      rfl (show r.prec≤r.edges from birthBudget) (show stepU (Nat.clog 2 size) 0≤r.edges from huM)
  have cap : p₀+1≤W := by
    simpa only [Fintype.card_fin] using hMenu
  have hP : 10*M≤p₀ :=
    native_register_precision_ge_tenM created a M (stepU (Nat.clog 2 size) 0)
      (CENTER fixed).val ha
  let pick : Fin (p₀+1) ↪ Fin W := Fin.castLEEmb cap
  let mode (w : Orders d) : PublicMenu mask i₀ p₀ :=
    publicAnchoredMenu d mask i₀ hr hc (anchor d w.1) (off _)
      ⟨w.2.val, all_physical_orders_legal d he (by positivity) M p₀ hCube hP _ w.2⟩
  refine ⟨hp,pick,mode,fun w=>public_anchored_support d mask i₀ hr hc _ _ _,?_,?_⟩
  · rw [Fintype.card_prod,moment_orders_count,Fintype.card_fin]
  intro sign
  dsimp only
  let idx := Fintype.equivFin (Wire R)
  let obs (w : Orders d) : ℚ := readRational p₀ f hf (by
    letI : DecidableEq (Fin 64) := fun x y => Classical.propDecidable (x=y)
    letI : DecidableEq (Page a b (Fin 64)) := fun x y => Classical.propDecidable (x=y)
    exact clear d (anchor d w.1) w.2)
    (J8R64.highFirstFromBoxes p₀ hp f ell hℓ (pick.trans (fullPrintedRoster size b f ell created d F ready))
      (fun j => publicHighObservation size b f ell created d F Q₀ ha hu huM ready hf sign
        (pick j) (mode w)))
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
      publicHighObservation size b f ell created d F Q₀ ha hu huM ready hf sign
        (pick j) (mode w)
    have read := J8R64.full_precision_signed_first_from_grouped_boxes d e he lowL a rfl s (off s)
      idx hCube capacity F sign
      (fun g v rr k => (genuineBase d a g v rr k).divX) (fun _ _ _ _=>0) n
      (fun x => (genuineCross d a p₀ n.val he lowL s x).divX) (fun _=>0)
      p₀ ell hp hP hℓ f hf hF (pick.trans (fullPrintedRoster size b f ell created d F ready)) recv
    apply read
    intro j
    let z := pick j
    have receipt := public_high_uses_literal_projection size C b f ell created d F Q₀
      ha hu huM ready hf cfg stable hF sign z (mode w)
    have bound := seated_actual_children_high_observation d mask wordsR wordsC hC hB i₀
      rfl hr hc (centerNonzero (CENTER sign))
      (extremeCenter_index S₀ ∆ (ROOT sign) (ready sign) ha hu huM)
      e he lowL p₀ ell created f hf hp hCreated hF hℓ s (off s) n hon F sign idx
      (chosenRep f.natDegree W (ready sign).fit z)
    have addr := literal_address_at_sample S₀ ∆ (ROOT sign) (ready sign) (CENTER sign) z
    rw [addr] at receipt
    exact receipt.trans bound
  refine ⟨?_,publicAllPinDecoder_exact d e he hL F sign off sat obs hCoeff⟩
  intro w
  exact (hCoeff w).trans ((J9R18Compiled.firstCoefficient_exact d e he F
    (anchor d w.1) w.2 sign (fun _ _ _ _=>0) (fun _=>0)).symm)

#print axioms fullPrintedRoster
#print axioms fixed_printed_full_roster_decodes_all_signs

end
end J9R20SameFile

