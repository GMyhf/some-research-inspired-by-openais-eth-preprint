import Paper7.FinitePrecisionMarkedMenu

/-! The ordinary signed-unit padding and full template packing are
constructed from the original subdivided graph. Its old tables may
change arbitrarily with the input. Matched seat and batch maps depend
only on the original incidence and vertex words. -/

namespace Paper7.OrdinaryMenu

open NativeNetwork SourceFilling SourceHost MarkerBatch SourceSeats
open scoped BigOperators

variable {a b₀ r:ℕ} {R U V:Type} [CommRing R] [Fintype U] [Fintype V]
  (own:U×Bool→V) (l:V→SourceSeats.Word a r) (c:U→SourceSeats.Word a r)

abbrev Tensors (own:U×Bool→V) (R:Type) := (v:V)→({e:U×Bool // own e=v}→Bool)→R

abbrev E (own:U×Bool→V) (l:V→SourceSeats.Word a r) (c:U→SourceSeats.Word a r) (b₀:ℕ) :=
  (U×Bool) ⊕ (Added own l c (height a b₀) × Bool)

/-- The unmarked wire-to-class map does not read any tensor entry. -/
noncomputable def oldCell (w:E own l c b₀) : Cell a r :=
  (rowWord own l c (height a b₀) (Sum.map own id w),
   colWord own l c (height a b₀) (Sum.map Prod.fst Prod.fst w))

variable (room:∀u v,adjust (oldLoad own l c u v)≤height a b₀)

include room in
theorem fiber_count (z:Cell a r) : Fintype.card (Fibre (oldCell (b₀:=b₀) own l c) z)=height a b₀ := by
  let T:Tensors own ℤ:=fun _ _=>0
  have even:Even (height a b₀):=⟨b₀*2*2^a,by unfold height;ring⟩
  let eq : Fibre (oldCell own l c (b₀:=b₀)) z ≃ HostClass own l c (height a b₀) T z.1 z.2:=
    Equiv.subtypeEquivRight (fun _=>Prod.ext_iff)
  exact (Fintype.card_congr eq).trans (all_classes own l c _ T even room ..)

noncomputable def base : Seat a r b₀ ≃ E own l c b₀ :=
  assemble (oldCell own l c) fun z=>Fintype.equivOfCardEq ((class_size z).trans (fiber_count own l c room z).symm)

theorem base_class (z:Seat a r b₀) : oldCell own l c (base own l c room z)=cell z :=
  assemble_cell _ _ _

def baselineQuarter (a h:ℕ) := h*2^(2*a-1)

theorem marker_balance (a h:ℕ) (ha:0<a) :
    baselineQuarter a h*4=h*Fintype.card (Batch a) := by
  rw [baselineQuarter,batch_card,←pow_mul,show a*2=2*a by omega]
  have e:2^(2*a)=2^(2*a-1)*2:=by
    rw [←pow_succ,show (2*a-1)+1=2*a by omega]
  rw [e];ring

noncomputable def splitCopies (a h:ℕ) (ha:0<a) :
    Copies (2*baselineQuarter a h) ≃ Copies (baselineQuarter a h) ⊕ (Fin h×Batch a) :=
  MarkedSeats.copies (by rw [←marker_balance a h ha];ring)

def batches (lam a:ℕ) := 3*2^(lam-(15*a+4))

/-- The resulting number of real physical wires is the printed target
M for the source's constant group count. -/
theorem printed_wires (lam a:ℕ) (order:15*a+4≤lam) (ha:0<a) :
    NativePackets.wires (full a (pages a 64 (2*baselineQuarter a (batches lam a))))=3*2^(lam-2) := by
  have id : (64:ℕ)^a=2^(6*a):=by rw [pow_mul];norm_num
  have ex : (lam-(15*a+4))+(2*a-1)+3+6*a+6*a+a=lam-2:=by omega
  have calcW:NativePackets.wires (full a (pages a 64 (2*baselineQuarter a (batches lam a))))=
      (64^a*64^a)*((2*baselineQuarter a (batches lam a))*4)*2^a:=by simp [NativePackets.wires,full,pages]
  rw [calcW,id,baselineQuarter,batches,←ex]
  simp only [pow_add];ring

variable {h:ℕ} (T:Tensors own R) (ha:0<a)
  (fit:∀u v,adjust (oldLoad own l c u v)≤height a (baselineQuarter a h))

noncomputable abbrev baseline := combined own l c (height a (baselineQuarter a h)) T
noncomputable abbrev graph := MarkerHost.host (baseline (h:=h) own l c T) (MarkedSeats.blocks a r h) a
noncomputable abbrev q := splitCopies a h ha
noncomputable abbrev layout := MarkedSeats.packed (splitCopies a h ha) (baseline own l c T) (base own l c fit)

theorem original_count : contraction (graph (h:=h) own l c T)=contraction (subdivide own T) := by
  rw [graph,MarkerHost.host_count,baseline,same_count]

noncomputable abbrev owners (i:Fin a) := MarkedSeats.ownership (splitCopies a h ha) (baseline own l c T)
  (base own l c fit) (rowWord own l c (height a (baselineQuarter a h))) (colWord own l c (height a (baselineQuarter a h)))
  (base_class own l c fit) i

set_option maxHeartbeats 1300000 in
theorem first_level {n:ℕ} (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (ac:ModeLabels.Active i.val t)
    (β:SelectedRows.Address (symbols (r:=r) (b:=2*baselineQuarter a h) i) i.val n) (g:Fin r) :
    (2:R)^(NativePackets.wires (layout own l c T ha fit).P/(16*r))∣NativeNetwork.contraction
      (SelectedRecurrence.childNet (symbols i) i.isLt t z (layout own l c T ha fit) (owners own l c T ha fit i) β g) := by
  exact MarkedSeats.linear_return (splitCopies a h ha) (baseline own l c T) (base own l c fit)
    (rowWord own l c _) (colWord own l c _) (base_class own l c fit) rfl (marker_balance a h ha) i t z φ ac β g

set_option maxHeartbeats 1300000 in
theorem full_chart (hr:0<r) (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:R)
    (φ:TruncatedProbeMenu.Base→+*R) (ac:ModeLabels.Active i.val t) :
    (2:R)^(NativePackets.wires (layout own l c T ha fit).P/16)∣NativePackets.deformation (layout own l c T ha fit).P
      (leftValue (layout own l c T ha fit)) (rightValue (layout own l c T ha fit)) (NativePackets.weights (layout own l c T ha fit).P t z) := by
  exact MarkedSeats.integral_probe (splitCopies a h ha) (baseline own l c T) (base own l c fit)
    (rowWord own l c _) (colWord own l c _) (base_class own l c fit) rfl (marker_balance a h ha) hr i t z φ ac

#print axioms original_count
#print axioms printed_wires
#print axioms first_level
#print axioms full_chart

end Paper7.OrdinaryMenu
