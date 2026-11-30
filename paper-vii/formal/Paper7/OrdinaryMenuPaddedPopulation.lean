import Paper7.OrdinaryMenuPaddedSize
import Paper7.AlgebraPermissionFileBounds
import Paper7.AlgebraPrintedWidths
import Paper7.AlgebraTwoPrinted

/-! Constants for the fixed Hamiltonian permission core. All free signs
are old literal positions. The actual number of variable and clause records
is bounded by the number of its physical D wires, even on zero instances. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore
open PhysicalCells TwoPrinted OrdinaryPermissions CNFCloning SourceFormula PermissionUniversalSchedule
open scoped Classical BigOperators
theorem cells_power (a:ℕ):(64^(2*a))^2=(2:ℕ)^(24*a):=by
  rw [show 64=(2:ℕ)^6 from rfl,←pow_mul,←pow_mul]
  congr 1
  omega
variable {N:ℕ} (root:Fin N) (s:Pins N→Bool)
def s₀:=Fintype.card (Nodes (F root s))
def level_:=depth (s₀ root s) (lengthSum (F root s))
def ar:=2*(level_ root s/131072)
set_option maxHeartbeats 1200000 in
theorem original_records (large:2≤N):s₀ root s≤wires root s:=by
  have h:=PermissionFileBounds.shape (K:=printedK N) root s large (PrintedWidths.positive_copies N)
  simpa only [s₀,Nodes,Fintype.card_sum,Fintype.card_fin,wires,Fintype.card_prod,Fintype.card_bool,positions,Nat.mul_comm] using h

theorem old_positive (large:2≤N):0<P (N:=N) (K:=printedK N):=by
  rw [pin_dimension,edge_dimension];exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (PrintedWidths.positive_copies N)
theorem genuine (large:2≤N):0<wires root s:=
  (old_positive (N:=N) large).trans_le (Fintype.card_le_of_embedding (inWire root s))

theorem padded_population (large:2≤N) (enough:200000≤Nat.clog 2 N):
    mass (level_ root s)≤3840*P (N:=N) (K:=printedK N):=by
  have density:=PhysicalCells.printed_density root s enough
  have lin:=Padded.linear_size (s₀ root s) (lengthSum (F root s))
  have records_:=original_records root s large
  have occ:wires root s=2*lengthSum (F root s):=by simp only [wires,Fintype.card_prod,Fintype.card_bool,positions,Nat.mul_comm]
  have Ppos:=old_positive (N:=N) large
  change mass (depth (s₀ root s) (lengthSum (F root s)))≤_
  omega

theorem ample (large:2≤N)(Δ t:ℕ) (pay:1+Nat.clog 2 (1024*(2*t^2*Δ)+1)+24*ar root s≤level_ root s):
    2*t^2*(64^(2*ar root s))^2*Δ≤wires root s:=by
  let M:=wires root s;let L:=level_ root s;let a:=ar root s;let Z:=2*t^2*Δ
  let e:=Nat.clog 2 (1024*Z+1)
  have records_:s₀ root s≤M:=original_records root s large
  have pos:0<M:=genuine root s large
  have occ:M=2*lengthSum (F root s):=by simp only [M,Fintype.card_prod,Fintype.card_bool,positions,Nat.mul_comm]
  have size:= (PermissionUniversalSchedule.sizes (s₀ root s) (lengthSum (F root s))).2.2
  change 2^L<128*(s₀ root s+2*lengthSum (F root s)+2) at size
  have big:2^L≤512*M:=by omega
  have fee:1024*Z≤2^e:= (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) _)
  have steps:e+24*a≤L:=by change 1+e+24*a≤L at pay;omega
  have ceiling:(2:ℕ)^e*2^(24*a)≤512*M:=by rw [←pow_add];exact (Nat.pow_le_pow_right (by decide) steps).trans big
  have paid:= (Nat.mul_le_mul_right (2^(24*a)) fee).trans ceiling
  have d:(64^(2*a))^2=(2:ℕ)^(24*a):=cells_power a
  change 2*t^2*(64^(2*a))^2*Δ≤M
  rw [d,show 2*t^2*2^(24*a)*Δ=Z*2^(24*a) from Nat.mul_right_comm ..]
  rw [Nat.mul_assoc] at paid;omega

theorem eventual_ample (t Δ:ℕ):∀ᶠ N:ℕ in Filter.atTop,∀(r:Fin N)(s:Pins N→Bool),
    2*t^2*(64^(2*ar r s))^2*Δ≤wires r s:=by
  let E:=Nat.clog 2 (1024*(2*t^2*Δ)+1)
  filter_upwards [Filter.eventually_ge_atTop 2,MainSparse.clog_atTop.eventually (Filter.eventually_ge_atTop (2*(E+2)))] with N large logN r s
  have two:(N*(N-1))≤P (N:=N) (K:=printedK N):=by rw [pin_dimension,edge_dimension];exact Nat.le_mul_of_pos_right _ (PrintedWidths.positive_copies N)
  have nbound:N≤P (N:=N) (K:=printedK N):=(Nat.le_mul_of_pos_right _ (by omega:0<N-1)).trans two
  have pin:Fintype.card (CopyCuts.Port N (printedK N))≤lengthSum (F r s):=(Fintype.card_le_of_embedding (inPos r s)).trans_eq (positions _)
  have order:Nat.clog 2 N≤level_ r s:=Nat.clog_mono_right _ (show N≤64*(s₀ r s+2*lengthSum (F r s)+2) by change N≤Fintype.card (CopyCuts.Port N (printedK N)) at nbound;omega)
  apply ample r s large Δ t
  change 1+E+24*(2*(level_ r s/131072))≤level_ r s
  omega
end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.padded_population
#print axioms Paper7.OrdinaryMenuCore.eventual_ample
