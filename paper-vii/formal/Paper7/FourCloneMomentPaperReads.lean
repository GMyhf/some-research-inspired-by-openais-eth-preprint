import Paper7.FourCloneMomentStableRead
import Paper7.FourCloneMomentPaperRing

/-! Acquire the printed scalar at each requested source-child address
inside the canonical extension-word implementation. The stages after
these inputs operate only on public graph data and the observed bits. -/
noncomputable section
namespace Paper7.FourCloneMoment.OriginalFile
open CNF Label PaperRing FinitePrecision NativeNetwork NativePackets ModeLabels Locations
open scoped Classical BigOperators
variable {V K:Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
variable (G:Finset (V×V)) (key:V→K) (regular:∀v,GraphCutMoments.degree G v=3)
variable {N E X:ℕ} (vertex:V≃Fin N) (edge:G≃Fin E) (external:K≃Fin X)
abbrev field:=WordAt (inputSize G) (precision G)
abbrev form (σ:V→Bool):=layout (R:=field G) G key regular vertex edge external σ
abbrev chart_ (σ:V→Bool):=ownership (R:=field G) G key regular vertex edge external σ
abbrev tag_:=symbols G key regular vertex edge external
abbrev paperPrint (σ:V→Bool):=print_ (R:=field G) G key regular vertex edge external σ
variable (σ:V→Bool) (large:4≤PermissionSchedule.appendixDepth (inputSize G))
abbrev B:=NativePhysicalSlots.Packing.packets (physicalTag G key regular (ids G vertex edge) (tape G key regular vertex edge external))
abbrev Us:=TileKey (B G key regular vertex edge external) 64
abbrev pinSet:=positions G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ)
def baseObject (g:Fin 64):field G:=
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ;let s:=tag_ G key regular vertex edge external
  contraction (SelectedRecurrence.childNet s (Nat.zero_lt_succ _) (Kernel.last _) (0:field G) F O (Mode.baseline (n:=precision G) s) g)
def momentObject (t:Us G key regular vertex edge external) (b:Fin (pinSet G key regular vertex edge external σ t).card):field G:=
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ;let s:=tag_ G key regular vertex edge external
  let o:=getOrder G regular σ F O (Nat.zero_lt_succ _) (read_limit G (width_ G regular large)) t b
  contraction (SelectedRecurrence.childNet s (Nat.zero_lt_succ _) (Kernel.last _) (0:field G) F O (Mode.singleton s t.1 t.2.2 o) (src s t.1 t.2.2))
def zeroWords (g:Fin 64):ℤ:=read (inputSize G) (precision G) (baseObject G key regular vertex edge external σ g)
def singleWords (t:Us G key regular vertex edge external) (b:Fin (pinSet G key regular vertex edge external σ t).card):ℤ:=
  read (inputSize G) (precision G) (momentObject G key regular vertex edge external σ large t b)
def output:V→Bool:=sortedInterpret G regular (fun _=>false) (form G key regular vertex edge external (fun _=>false))
  (chart_ G key regular vertex edge external (fun _=>false)) (tag_ G key regular vertex edge external) (paperPrint G key regular vertex edge external (fun _=>false))
  (zeroWords G key regular vertex edge external σ) (singleWords G key regular vertex edge external σ large)
include large in
theorem paper_geometry (pairs:twoPins key):
    let F:=form G key regular vertex edge external σ
    Routing.separate F ∧ (∀v,¬Routing.last_ F (pinWire G v)) ∧ B G key regular vertex edge external*2^(k G+1)≤3*Fintype.card (Wire G):=by
  let id:=ids G vertex edge;let keys:=blocks G vertex edge external;let letters:=alphabet G
  have pos:0<64^(k G)*(64*(63*(64*63))):=Nat.mul_pos (by positivity) (by decide)
  have shape:=physical G key regular id keys letters pos pairs (depth G large) large
  have ends:=seats_valid (R:=field G) G key regular id keys letters pos pairs (depth G large) large σ
  exact ⟨ends.1,ends.2.1,shape.2.1⟩
include large in
theorem paper_zero (pairs:twoPins key) (g:Fin 64):
    zeroWords G key regular vertex edge external σ g=baseNat G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ) g:=by
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ;let s:=tag_ G key regular vertex edge external
  have geo:=paper_geometry G key regular vertex edge external σ large pairs
  have cap:=Bounds.baseline (baseline_fit G regular σ F O g) ((Nat.mul_comm ..).trans_le geo.2.2)
  have wide:=width_ G regular large
  unfold zeroWords baseObject
  rw [base_acquired G regular σ F O s (Nat.zero_lt_succ _) (into _ _) (Nat.zero_lt_succ _) (paperPrint G key regular vertex edge external σ) geo.1,
    PaperRing.exact _ _ _ (cap.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (by omega)))]
theorem paper_moment (pairs:twoPins key) (t:Us G key regular vertex edge external) (b:Fin (pinSet G key regular vertex edge external σ t).card):
    singleWords G key regular vertex edge external σ large t b=
      momentNat G regular σ (form G key regular vertex edge external σ) (chart_ G key regular vertex edge external σ) (tag_ G key regular vertex edge external) t.1 t.2.2 b.val:=by
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ;let s:=tag_ G key regular vertex edge external
  let o:=getOrder G regular σ F O (Nat.zero_lt_succ _) (read_limit G (width_ G regular large)) t b
  have geo:=paper_geometry G key regular vertex edge external σ large pairs
  let pos:=sortedSeats G regular σ F O t b
  obtain ⟨v,here⟩:∃v,allPorts G regular σ F O ⟨t,pos.val⟩=pinWire G v:=(Finset.mem_filter.mp pos.property).2
  have eq_:pinPos G regular σ F O v=⟨t,pos.val⟩:=(congrArg (allPorts G regular σ F O).symm here).symm.trans (Equiv.symm_apply_apply _ _)
  have loc:tileOf G regular σ F O v=t:=congrArg Sigma.fst eq_
  have apart:=pin_crosses (R:=field G) G key regular σ (ids G vertex edge) (tape G key regular vertex edge external) v
  change src s (tileOf G regular σ F O v).1 (tileOf G regular σ F O v).2.2≠dst s (tileOf G regular σ F O v).1 (tileOf G regular σ F O v).2.2 at apart
  rw [loc] at apart
  have cap:=actual_bits G regular σ F O s (Nat.zero_lt_succ _) geo.2.2 t.1 t.2.2 b.val
    (b.isLt.trans_le (positions_bound G regular σ F O (Nat.zero_lt_succ _) t))
  unfold singleWords momentObject
  rw [moment_acquired G regular σ F O s (Nat.zero_lt_succ _) (into _ _) (Nat.zero_lt_succ _) (paperPrint G key regular vertex edge external σ) geo.1 _ _ o apart]
  rw [show o.val=b.val from rfl,PaperRing.exact _ _ _ (cap.2.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) (width_ G regular large)))]
theorem paper_pins (pairs:twoPins key):output G key regular vertex edge external σ large=σ:=by
  let F:=form G key regular vertex edge external σ;let O:=chart_ G key regular vertex edge external σ;let s:=tag_ G key regular vertex edge external
  change sortedInterpret G regular σ F O s (paperPrint G key regular vertex edge external σ) _ _=σ
  have zero_:=funext (paper_zero G key regular vertex edge external σ large pairs)
  have all_:=funext (fun t=>funext (paper_moment G key regular vertex edge external σ large pairs t))
  rw [zero_,all_]
  exact from_naturals G regular σ F O s _ (paper_geometry G key regular vertex edge external σ large pairs).2.1
end Paper7.FourCloneMoment.OriginalFile
#print axioms Paper7.FourCloneMoment.OriginalFile.paper_pins
