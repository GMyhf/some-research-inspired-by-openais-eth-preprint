import Paper7.FourCloneMomentCompletedDecoder
import Paper7.FourCloneMomentCompletedAddresses

/-! Supply only the 10M-bit projections of the true complete registers.
The postprocessor obtains every baseline and gain from the public graph,
then decodes the pinned bits with the same sorted integer moments. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations
  ProbeDerivative NativeProbes
open scoped Classical BigOperators Polynomial
set_option maxHeartbeats 220000
attribute [local irreducible] SelectedRecurrence.childNet NativeNetwork.contraction
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
variable (σ:V→Bool) (large:4≤PermissionSchedule.appendixDepth (inputSize G))
abbrev word10:=WordAt (inputSize G) (TenMenu.budget G)
abbrev menus (t:Us_ G key regular vertex edge external):=Seats_ G key regular vertex edge external (fun _=>false) t→Fin (TenMenu.points G)→word10 G
def payload (t:Us_ G key regular vertex edge external) (b:Seats_ G key regular vertex edge external σ t) (j:Fin (TenMenu.points G)):word10 G:=
  let hi:=Completed.file_ G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ)
    (tag_ G key regular vertex edge external) (Nat.zero_lt_succ _) t.1 t.2.2 (origin_ G key regular vertex edge external σ large t b) j
  NativeDerivative.lower (inputSize G) (TenMenu.available G regular large).2.1 hi
def decode10 (t:Us_ G key regular vertex edge external) (b:Seats_ G key regular vertex edge external (fun _=>false) t)
    (values:Fin (TenMenu.points G)→word10 G):ℤ:=
  let ρ:=fun _:V=>false;let F:=form G key regular vertex edge external ρ;let O:=chart_ G key regular vertex edge external ρ
  let s:=tag_ G key regular vertex edge external;let q:=TenMenu.budget G;let ss:=inputSize G
  let live:=Nat.zero_lt_succ (k G);let ord:=origin_ G key regular vertex edge external ρ large t b
  let den:=U O.tiles s live t.1 t.2.2 b.val
  let gain:=Completed.backgroundGain G regular ρ F O s live t.1 t.2.2 ord
  let centeredWord:=NativeIntegerCRT.centered (2^q) (read ss q ((den:word10 G)*(NativeProbes.interpolate (fun j:Fin (q+1)=>TenMenu.bins ss q j.val) values).coeff 1))
  (centeredWord.toNat/gain:ℕ)
def graphZero (g:Fin 64):ℤ:=
  let ρ:=fun _:V=>false;let F:=form G key regular vertex edge external ρ;let O:=chart_ G key regular vertex edge external ρ
  ↑(baseNat G regular ρ F O g)
def restored10 (values:(t:Us_ G key regular vertex edge external)→menus G key regular vertex edge external t):V→Bool:=
  let ρ:=fun _:V=>false;let F:=form G key regular vertex edge external ρ;let O:=chart_ G key regular vertex edge external ρ;let s:=tag_ G key regular vertex edge external
  sortedInterpret G regular ρ F O s (paperPrint G key regular vertex edge external ρ)
    (graphZero G key regular vertex edge external) (fun t b=>decode10 G key regular vertex edge external large t b (values t b))
include large in
theorem graphZeros (pairs:twoPins key) (g:Fin 64):
    graphZero G key regular vertex edge external g=zeroWords G key regular vertex edge external σ g:=by
  let ρ:=fun _:V=>false
  rw [paper_zero G key regular vertex edge external σ large pairs]
  change (baseNat G regular ρ _ _ g:ℤ)=(baseNat G regular σ _ _ g:ℤ)
  rw [graph_base G regular ρ _ _ g (paper_geometry G key regular vertex edge external ρ large pairs).2.1,
    graph_base G regular σ _ _ g (paper_geometry G key regular vertex edge external σ large pairs).2.1]
  rfl
theorem completedOrder (pairs:twoPins key) (t:Us_ G key regular vertex edge external) (b:Seats_ G key regular vertex edge external σ t):
    decode10 G key regular vertex edge external large t b (payload G key regular vertex edge external σ large t b)=
    singleWords G key regular vertex edge external σ large t b:=by
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ
  let s:=tag_ G key regular vertex edge external;let ord:=origin_ G key regular vertex edge external σ large t b
  let enough:=TenMenu.available G regular large;let geo:=paper_geometry G key regular vertex edge external σ large pairs
  let loc:=pin_location G key regular vertex edge external σ t b
  have dim:=schedule G regular large;dsimp only at dim;rw [←depth G large] at dim
  have room:1<k G+1:=by rw [depth G large];omega
  have mpos:0<M G:=by have h:=enough.1;unfold TenMenu.budget at h;omega
  have actual:=Completed.measured G regular σ F O s (Nat.zero_lt_succ _) room (paperPrint G key regular vertex edge external σ)
    geo.1 geo.2.1 t.1 t.2.2 ord loc.1 enough.2.1 (Nat.le_succ _) (TenMenu.separated G enough.1 enough.2.2.2)
    loc.2.2 geo.2.2 dim.1 mpos loc.2.1
  rw [paper_moment G key regular vertex edge external σ large pairs]
  exact congrArg (fun z:ℕ=>(z:ℤ)) actual
theorem completedSigns (pairs:twoPins key):
    restored10 G key regular vertex edge external large (payload G key regular vertex edge external σ large)=σ:=by
  apply Eq.trans _ (paper_pins G key regular vertex edge external σ large pairs)
  unfold restored10 output
  apply congrArg₂ (sortedInterpret G regular (fun _=>false) _ _ _ _)
  · exact funext (graphZeros G key regular vertex edge external σ large pairs)
  · exact funext (fun t=>funext (completedOrder G key regular vertex edge external σ large pairs t))
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.completedSigns
