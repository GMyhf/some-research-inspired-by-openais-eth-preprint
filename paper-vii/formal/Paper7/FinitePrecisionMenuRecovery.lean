import Paper7.FinitePrecisionIntegralMenu
import Paper7.AlgebraCompleteRoot

/-! The strong hidden placement, with the actual physical capacity at
each group, as one original frozen root. Nonadaptive high probe digits
above M/16 suffice for its original integral contraction. -/

namespace Paper7.StrongMenu

open NativeNetwork NativePackets NativeShadow NativeMesh NativeBudget ModeLabels
  SourceSeats SourceHost SourceFilling NativeCongruence ProbeAccess
open scoped BigOperators

variable {a h u:ℕ} {S A R E V I:Type} [CommRing S] [CommRing A] [CommRing R] [Algebra ℚ R]
 [Algebra TruncatedProbeMenu.Base A] [Fintype E] [Fintype V] [Fintype I]
 (own:E×Bool→V) (l:V→Word a 64) (c:E→Word a 64) (T:OrdinaryMenu.Tensors own A)
 (ha:0<a) (fit:∀i j,adjust (oldLoad own l c i j)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))

noncomputable abbrev base := OrdinaryMenu.baseline (h:=h) own l c T
noncomputable abbrev net := OrdinaryMenu.graph (h:=h) own l c T
noncomputable abbrev seats := MarkedSeats.wire (OrdinaryMenu.splitCopies a h ha) (base own l c T)
  (OrdinaryMenu.base own l c fit)
noncomputable abbrev row := MarkedSeats.leftLabel (h:=h) (base own l c T) (rowWord own l c (SourceSeats.height a (OrdinaryMenu.baselineQuarter a h)))
noncomputable abbrev col := MarkedSeats.rightLabel (h:=h) (base own l c T) (colWord own l c (SourceSeats.height a (OrdinaryMenu.baselineQuarter a h)))

omit [Algebra TruncatedProbeMenu.Base A] in
theorem labels (z:Seat a 64 (2*OrdinaryMenu.baselineQuarter a h)) :
    (row own l c T ((net (h:=h) own l c T).left (seats own l c T ha fit z)),
     col own l c T ((net (h:=h) own l c T).right (seats own l c T ha fit z)))=cell z :=
  MarkedSeats.wire_cell _ (base own l c T) _ _ _ (OrdinaryMenu.base_class own l c fit) z

noncomputable abbrev layout := OrdinaryMenu.layout own l c T ha fit
variable (hu:0<u) (ua:u≤a) (active:u≤wires (layout own l c T ha fit).P)
 (nodes:Points a u→Fin (wires (layout own l c T ha fit).P*(2^(a+1)-1)+1)→S)
 (sep:∀t,NativeProbes.Separated (nodes t))

noncomputable def root : Frozen S (net (h:=h) own l c T) :=
  SourceSeats.root (net own l c T) (seats own l c T ha fit) (row own l c T) (col own l c T)
    (labels own l c T ha fit) ha hu ua active nodes sep

variable (D:Order S A R)

set_option maxHeartbeats 1200000 in
omit [Algebra TruncatedProbeMenu.Base A] in
theorem probe_power (p:ℕ) (t:Points a u) (j:Fin (wires (layout own l c T ha fit).P*(2^(a+1)-1)+1)) :
    let G:=root own l c T ha fit hu ua active nodes sep
    (2:NativeWords.Word A (G.index p t+1))^(wires (layout own l c T ha fit).P/16)∣word D G p t j := by
  let F:=layout own l c T ha fit
  let G:=root own l c T ha fit hu ua active nodes sep
  let i:Fin a:=⟨_,t.property.2.trans_le ua⟩
  let π:=NativeWords.reduce A (G.index p t+1)
  let z:=D.coeff (nodes t j)
  have pow:=OrdinaryMenu.full_chart own l c T ha fit (by decide) i t.val z
    (D.coeff.comp D.base) (NativeShadow.active t)
  obtain ⟨y,hy⟩:=pow
  refine ⟨π y,?_⟩
  change π ((localPoly F t).eval z)=_
  rw [local_eval,hy,map_mul,map_pow,map_ofNat]

variable (basis:Module.Basis I TruncatedProbeMenu.Base A)

set_option maxHeartbeats 1200000 in
theorem recover_original (p low:ℕ) (threshold:low≤wires (layout own l c T ha fit).P/16)
    (window:∀t:Points a u,low≤p+extra (wires (layout own l c T ha fit).P) t+1) :
    let G:=root own l c T ha fit hu ua active nodes sep
    Close D.embed (p+1) (recover basis D G p low (asked basis D G p low)) (D.embed (contraction (subdivide own T))) := by
  let G:=root own l c T ha fit hu ua active nodes sep
  have ok:=recovered basis D G p low window (fun t j=>dvd_trans (pow_dvd_pow _ threshold)
    (probe_power own l c T ha fit hu ua active nodes sep D p t j))
  rw [←OrdinaryMenu.original_count (h:=h) own l c T]
  exact ok

#print axioms root
#print axioms probe_power
#print axioms recover_original

end Paper7.StrongMenu
