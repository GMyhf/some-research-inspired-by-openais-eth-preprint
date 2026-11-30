import Paper7.GlobalLayoutForcedSwaps
import Paper7.AlgebraProbeRecovery

/-! Transport the full root source geometry, including every node's
ownership, tile orientation and physical padding proof. The same actual
local, complete, and reconstructed numbers occur at every named layout. -/
noncomputable section
namespace Paper7.GlobalLayout.Rename
open NativeNetwork NativeShadow NativePackets NativeMesh NativeProbes SourceHost
open scoped Classical BigOperators
variable {S A R I:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
  {N:Net A}

def freeze (u:Auto N) (G:Frozen S N):Frozen S N where
  a:=G.a
  B:=G.B
  u:=G.u
  ha:=G.ha
  hu:=G.hu
  hu_le:=G.hu_le
  F:=packing u G.F
  positive:=G.positive
  u_wires:=G.u_wires
  views t:=owner u G.F (G.views t)
  symbols:=G.symbols
  printed:=G.printed
  padding t:={capacity:=(G.padding t).capacity,row:=(G.padding t).row,col:=(G.padding t).col,padded:=(G.padding t).padded}
  probes:=G.probes
  separated:=G.separated

theorem child (D:Order S A R) (G:Frozen S N) (u:Auto N) (p:ℕ) (t:G.Point) (j:G.Probe) (β:G.Choice p t) (g:Fin 64):
    contraction (Frozen.child D (freeze u G) p t j β g)=contraction (Frozen.child D G p t j β g):=
  local_value u G.F (G.views t) g (Frozen.posted D G p t j β g) (Frozen.posted_local D G p t j β g)

theorem probe (D:Order S A R) (G:Frozen S N) (u:Auto N) (p:ℕ) (t:G.Point) (j:G.Probe):
    ProbeAccess.word D (freeze u G) p t j=ProbeAccess.word D G p t j:=by
  unfold ProbeAccess.word
  rw [local_eval,local_eval]
  exact congrArg (NativeWords.reduce A _) (complete u G.F _)

theorem recovered [Algebra TruncatedProbeMenu.Base A] [Fintype I] (b:Module.Basis I TruncatedProbeMenu.Base A)
    (D:Order S A R) (G:Frozen S N) (u:Auto N) (p h:ℕ):
    ProbeAccess.recover b D (freeze u G) p h (ProbeAccess.asked b D (freeze u G) p h)=
      ProbeAccess.recover b D G p h (ProbeAccess.asked b D G p h):=by
  have same:ProbeAccess.asked b D (freeze u G) p h=ProbeAccess.asked b D G p h:=by
    funext t j i q;unfold ProbeAccess.asked;rw [probe D G u p t j];rfl
  rw [same];rfl

variable {U:Type} [Fintype U]
def namedGeometry (N:Net A) {k:ℕ} (hk:2*k≤Fintype.card U) (G:Frozen S (disjoint N (forced A U))) (v:Fin k→Bool):Frozen S (disjoint N (forced A U)):=
  freeze (extend N (unitAuto (perm U hk v))) G

theorem named_count (N:Net A) {k:ℕ} (hk:2*k≤Fintype.card U) (G:Frozen S (disjoint N (forced A U))):
    Nat.card (Set.range (namedGeometry N hk G))=2^k:=by
  have inj:Function.Injective (namedGeometry N hk G):=by
    intro u v e
    apply injective N U hk G.F
    let w (H:Frozen S (disjoint N (forced A U))):Σa b:ℕ,Packing (disjoint N (forced A U)) a b:=⟨H.a,H.B,H.F⟩
    have h:(⟨G.a,⟨G.B,family N U hk G.F u⟩⟩:Σa b:ℕ,Packing (disjoint N (forced A U)) a b)=⟨G.a,⟨G.B,family N U hk G.F v⟩⟩:=congrArg w e
    have inner:(⟨G.B,family N U hk G.F u⟩:Σb:ℕ,Packing (disjoint N (forced A U)) G.a b)=⟨G.B,family N U hk G.F v⟩:=eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact eq_of_heq (Sigma.mk.inj_iff.mp inner).2
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Nat.card_congr (Equiv.ofInjective _ inj).symm

end Paper7.GlobalLayout.Rename
#print axioms Paper7.GlobalLayout.Rename.named_count
#print axioms Paper7.GlobalLayout.Rename.child
#print axioms Paper7.GlobalLayout.Rename.recovered
