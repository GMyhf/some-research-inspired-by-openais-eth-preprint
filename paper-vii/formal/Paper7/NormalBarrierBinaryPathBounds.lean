import Paper7.NormalBarrierBinaryPathTrial

/-! Count the actual added incidences, both orientations of every
subdivision edge, and the state bundles in the original parameters. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath BitPath Fingerprint
open scoped Classical

theorem bundle_width (w:ℕ):bundleBits w≤2*Nat.clog 2 (Nat.clog 2 (w+4)):=by
  let L:=Nat.clog 2 (w+4)
  have two:2≤L:=by
    change 2≤Nat.clog 2 (w+4)
    exact (show 2≤Nat.clog 2 (2^2) by rw [Nat.clog_pow 2 2 (by decide)]).trans (Nat.clog_mono_right 2 (by omega))
  have width_:w+4≤2^L:=Nat.le_pow_clog (by decide) _
  have max_:degree w≤L+1:=by
    apply max_le (by omega)
    apply (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr
    rw [pow_succ];omega
  have up:L≤2^(Nat.clog 2 L):=Nat.le_pow_clog (by decide) _
  have bound:bundleBits w≤Nat.clog 2 L+1:=by
    apply (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr
    rw [pow_succ];omega
  have pos:0<Nat.clog 2 L:=Nat.clog_pos (by decide) two
  change bundleBits w≤2*Nat.clog 2 L;omega

theorem linear_width (w:ℕ):bundleBits w≤4*(w+1):=by
  have c:=field_candidate_space w
  have rank:degree w≤2^degree w:=Nat.le_of_lt (Nat.lt_two_pow_self)
  have bb:bundleBits w≤degree w:=(Nat.clog_le_iff_le_pow (by decide:1<2)).mpr rank
  omega

variable {E S:Type} [Fintype E] {w:ℕ}
theorem edges:
    Fintype.card (Edge E w (groups w (bundleBits w)) (bundleBits w))≤Fintype.card E+3*w+2*bundleBits w:=
  extra_wires w (bundleBits w)
theorem linear_edges:
    Fintype.card (Edge E w (groups w (bundleBits w)) (bundleBits w))≤11*(Fintype.card E+w+1):=by
  have h:=extra_wires (E:=E) w (bundleBits w);have b:=linear_width w;omega
theorem ports_ (H:Host E S w) (distinct:Function.Injective H.wire) (D:ℕ)
    (arity:∀v,(ports H.endpt v).card≤D) (v:Site S w (groups w (bundleBits w))):
    (ports (endpoint (b:=bundleBits w) H) v).card≤6*max D (Nat.clog 2 (Nat.clog 2 (w+4))):=by
  have old:=degree_bound H distinct (bundle_pos w) D arity v
  have b:=bundle_width w
  have m₁:=Nat.le_max_left D (Nat.clog 2 (Nat.clog 2 (w+4)))
  have m₂:=Nat.le_max_right D (Nat.clog 2 (Nat.clog 2 (w+4)))
  omega
theorem short_tables (w:ℕ):2^(3*bundleBits w)≤(2*degree w)^3:=by
  rw [Nat.mul_comm 3,pow_mul]
  exact Nat.pow_le_pow_left (address_space w).le 3
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.ports_
#print axioms Paper7.NormalBarrier.BinaryPath.short_tables
