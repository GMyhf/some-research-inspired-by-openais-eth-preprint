import Paper7.FinitePrecisionOrdinaryMenu

/-! The coefficient-level divisibility before any numerical probe or
mode truncation, for the original integer-valued old clause tables
embedded as constants into the polynomial coefficient ring. -/

namespace Paper7.OrdinaryMenu

open NativeNetwork NativePackets NativeCauchy SourceHost SourceFilling SourceSeats ModeLabels
open scoped Polynomial

variable {a r h:ℕ} {R E V:Type} [CommRing R] [Fintype E] [Fintype V]
  (own:E×Bool→V) (l:V→SourceSeats.Word a r) (c:E→SourceSeats.Word a r)
  (T:Tensors own R) (ha:0<a) (fit:∀u v,adjust (oldLoad own l c u v)≤height a (baselineQuarter a h))

noncomputable def constTables : Tensors own R[X]:=fun v x=>Polynomial.C (T v x)

noncomputable abbrev formalHost := layout own l c (constTables own T) ha fit

noncomputable def polynomial (t:FinitePrecision.Word (a+1)) : R[X] :=
  let F:=formalHost own l c T ha fit
  deformation F.P (leftValue F) (rightValue F) (fun _ i j=>localKernel R (origin a) t (address F.P i j))

set_option maxHeartbeats 1200000 in
theorem integral_coeff (hr:0<r) (i:Fin a) (t:FinitePrecision.Word (a+1)) (φ:TruncatedProbeMenu.Base→+*R)
    (ac:ModeLabels.Active i.val t) (k:ℕ) :
    (2:R)^(wires (formalHost own l c T ha fit).P/16)∣(polynomial own l c T ha fit t).coeff k := by
  let F:=formalHost own l c T ha fit
  have h:=full_chart own l c (constTables own T) ha fit hr i t (Polynomial.X:R[X]) (Polynomial.C.comp φ) ac
  have eq : weights F.P t (Polynomial.X:R[X])=fun _ i j=>localKernel R (origin a) t (address F.P i j) := by
    funext q u v;exact MarkedSeats.variable_probe φ _ _ _
  change (2:R[X])^(wires F.P/16)∣deformation F.P (leftValue F) (rightValue F) (weights F.P t (Polynomial.X:R[X])) at h
  rw [eq] at h
  exact MarkedSeats.coefficient_power _ _ h k

#print axioms integral_coeff

end Paper7.OrdinaryMenu
