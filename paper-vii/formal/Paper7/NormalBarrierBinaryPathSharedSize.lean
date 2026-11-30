import Paper7.NormalBarrierBinaryPathSharedFile
import Paper7.NormalBarrierBinaryPathBounds

/-! Count the materialized shared-fanout chains together with the
state path, including the optional equality subdivision of every link. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Shared
open Fingerprint StatePath BitPath
open scoped Classical
variable {E S:Type} [Fintype E] {w:ℕ} (H:Host E S w)
theorem total_links:
    Fintype.card (Edge (Seg H) w (groups w (bundleBits w)) (bundleBits w))≤Fintype.card E+4*w+2*bundleBits w:=by
  have e:=extra_wires (E:=Seg H) w (bundleBits w)
  rw [(cards H).1] at e;omega
theorem binary_edges:
    2*Fintype.card (Edge (Seg H) w (groups w (bundleBits w)) (bundleBits w))≤24*(Fintype.card E+w+1):=by
  have e:=total_links H;have b:=linear_width w;omega
theorem positive_wires (hn:0<Fintype.card E+w):
    2*Fintype.card (Edge (Seg H) w (groups w (bundleBits w)) (bundleBits w))≤48*(Fintype.card E+w):=by
  have h:=binary_edges H;omega
theorem binary_valence (D:ℕ) (old:∀v,(ports H.endpt v).card≤D)
    (v:Site (Sites H) w (groups w (bundleBits w))):
    (ports (BitPath.endpoint (b:=bundleBits w) (host H)) v).card≤12*max D (Nat.clog 2 (Nat.clog 2 (w+4))):=by
  have e:=ports_ (host H) (chosen_injective H) (max D 2) (degree H D old) v
  let L:=Nat.clog 2 (Nat.clog 2 (w+4))
  have i:2≤Nat.clog 2 (w+4):=(show 2≤Nat.clog 2 (2^2) by rw [Nat.clog_pow 2 2 (by decide)]).trans (Nat.clog_mono_right 2 (by omega))
  have positive:0<L:=Nat.clog_pos (by decide) i
  change _≤12*max D L
  change _≤6*max (max D 2) L at e
  have b:max (max D 2) L≤2*max D L:=by
    have d:=Nat.le_max_left D L;have l:=Nat.le_max_right D L;omega
  omega
end Paper7.NormalBarrier.BinaryPath.Shared
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.binary_edges
#print axioms Paper7.NormalBarrier.BinaryPath.Shared.binary_valence
