import Paper7.NormalBarrierExposedSupport
import Paper7.FinitePrecisionExposingWindow

/-! True naturality of the high-precision zero-mode child down to
any quotient with a valid routing matrix. This maps the entries of
the actual high-ring return before comparing to the low-window hard
count, with no nilpotence assumption in the higher ring. -/

noncomputable section
namespace Paper7.NormalBarrier.ExposedSupport
open FinitePrecision NativeNetwork NativeTiles NativePackets NativeCauchy ModeLabels SelectedRows SelectedPacket
  NativePacketSum MenuRows ZeroMode SubdivisionSpin ExposedOrdinary SourceHost MarkerHost Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {R S:Type} [CommRing R] [CommRing S] {a B d r n:ℕ} {G:Layout a B} (L:TileMap G d r)
  (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R) (ψ:R→+*S)

include φ in
theorem map_packet (p:Fin B) (g:Fin r) (x:PBits L p g) :
    ψ (entry L s small t z (empty s d n) p g x)=entry L s small t (ψ z) (empty s d n) p g x := by
  simp only [zero_packet,map_prod,apply_ite ψ,map_sub,map_one,map_localVal L s t z φ ψ]

include φ in
theorem map_value (old:(g:Fin r)→Bits L g→R) (g:Fin r) :
    ψ (value L s small t z old (empty s d n) g)=value L s small t (ψ z) (fun j x=>ψ (old j x)) (empty s d n) g := by
  simp only [value,map_sum,map_mul,map_prod,map_packet L s small t z φ ψ]

variable {N:Net R} (F:Packing N a B) (O:Ownership F d r) (D:Binary N) (lab:Printed O.tiles s)
  (routing:Routing (weights F.P t (ψ z)) t)

include φ lab routing in
theorem map_spins (g:Fin r) :
    ψ (contraction (child (n:=n) s small t z F O g))=
      ∑x:Owned F O g→Bool,ψ (retainedRow F O g (route O.tiles t g (assign F O D (fun u=>x u.1)))) := by
  rw [child,SelectedRecurrence.child_value,map_value O.tiles s small t z φ ψ,
    zero_value O.tiles s small t (ψ z) routing lab,←(assignEquiv F O D g).sum_comp]
  change (∑x:Owned F O g×Bool→Bool,
    ψ (retainedRow F O g (route O.tiles t g (assign F O D x))*retainedCol F O g (assign F O D x)))=_
  simp only [map_mul,column_product,map_prod,apply_ite ψ,map_one,map_zero]
  exact collapse (W:=Owned F O g) (fun x=>ψ (retainedRow F O g (route O.tiles t g (assign F O D x))))

variable {E V U:Type} [Fintype E] [Fintype V] [Fintype U]
  (own:E×Bool→V) (T:OrdinaryMenu.Tensors own R) (pol:U→Bool)
  (F₀:Packing (network own T pol) a B) (O₀:Ownership F₀ d r)
  (lab₀:Printed O₀.tiles s) (ac:Active d t) (P₀:Plan own T pol F₀ O₀ t)
  (route₀:Routing (weights F₀.P t (ψ z)) t)

include φ lab₀ ac route₀ in
theorem map_hard (g:Fin r) :
    ψ (contraction (child (n:=n) s small t z F₀ O₀ g))=
      ∑h:Hard own T pol F₀ O₀ t P₀ g→Bool,ψ (hardFactor own T pol F₀ O₀ t P₀ g h) := by
  rw [map_spins s small t z φ ψ F₀ O₀ (binary own T pol) lab₀ route₀ g,
    ←(coding own T pol F₀ O₀ s small t lab₀ ac P₀ g).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl; intro h _
  simp only [retained own T pol F₀ O₀ s small t lab₀ ac P₀ h,allEqual,apply_ite ψ,map_zero,map_one,map_mul]
  exact by classical simp [mul_ite]

include φ lab₀ ac route₀ in
theorem map_hard_root (g:Fin r) :
    ψ (contraction (child (n:=n) s small t z F₀ O₀ g))=
      if g=P₀.core then ψ (contraction (subdivide own T)) else 1 := by
  rw [map_hard s small t z φ ψ own T pol F₀ O₀ lab₀ ac P₀ route₀ g]
  by_cases eq:g=P₀.core
  · subst g; rw [if_pos rfl]
    have old:=ExposedOrdinary.original own T pol
    rw [network,disjoint_value,signed_value,mul_one] at old
    rw [old,map_sum,←((coreEdge own T pol F₀ O₀ t P₀).arrowCongr (Equiv.refl Bool)).sum_comp]
    apply sum_congr rfl; intro x _
    rw [hardFactor,←(coreRow own T pol F₀ O₀ t P₀).prod_comp]
    rfl
  · rw [if_neg eq]
    letI:IsEmpty (Hard own T pol F₀ O₀ t P₀ g):=⟨fun e=>eq e.property.symm⟩
    letI:IsEmpty (Old own T pol F₀ O₀ g):=⟨fun v=>eq (v.property.symm.trans (P₀.hardOwner v.val))⟩
    simp [hardFactor]

end Paper7.NormalBarrier.ExposedSupport

#print axioms Paper7.NormalBarrier.ExposedSupport.map_hard_root
