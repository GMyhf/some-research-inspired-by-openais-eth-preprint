import Paper7.DenseGridAdmissibility
import Paper7.DenseGridSuperpolynomial

/-! The real number of binary wires, the source scale, the active gate
and the native 1/1000 packet power are checked on the floor-scheduled
square itself. The sharper Boolean density obstruction eventually rules
out the lower single input threshold for every fixed b. -/
namespace Paper7.DenseGridPrice.Physical
open Filter
open scoped Topology

theorem vertices_grow (c:ℕ):∀ᶠ w:ℕ in atTop,c≤D (gridSide w):=by
  filter_upwards [grid_side_growth 1,eventually_ge_atTop (c^2)] with w g h
  exact (Nat.pow_le_pow_iff_left (by decide:2≠0)).mp (h.trans g.2)

theorem scale_wires : ∀ᶠ w:ℕ in atTop,
    D (gridSide w)*w≤M (gridSide w) w ∧ M (gridSide w) w≤2*D (gridSide w)*w ∧ scale w≤2*M (gridSide w) w:=by
  filter_upwards [parameters,eventually_ge_atTop 1] with w par hw
  let n:=gridSide w
  have pos:1≤n:=par.1
  have count:(n+1)^2≤2*n*(n+1):=by
    have a:n+1≤2*n:=by omega
    simpa only [pow_two] using Nat.mul_le_mul_right (n+1) a
  have lower:D n*w≤M n w:=by rw [D,M,Nat.mul_comm w];exact Nat.mul_le_mul_right _ count
  have upper:M n w≤2*D n*w:=by unfold M D;nlinarith
  have balance:D n≤M n w:=(Nat.le_mul_of_pos_right _ hw).trans lower
  exact ⟨lower,upper,by change D n+M n w≤2*M n w;omega⟩

theorem printed_size (K:ℕ):∀ᶠ w:ℕ in atTop,K≤(scale w/(4*w)).log2:=by
  filter_upwards [vertices_grow (4*2^K),scale_wires,eventually_ge_atTop 1] with w dim wires pos
  have h:2^K*(4*w)≤scale w:=by
    have d:=Nat.mul_le_mul_right w dim
    change _≤D (gridSide w)+M (gridSide w) w
    nlinarith only [d,wires.1,Nat.zero_le (D (gridSide w))]
  have cap:2^K≤scale w/(4*w):=(Nat.le_div_iff_mul_le (by positivity)).mpr h
  exact (Nat.le_log2 (by have a:0<2^K:=Nat.two_pow_pos _;omega)).mpr cap

set_option exponentiation.threshold 1500 in
theorem active_root : ∀ᶠ w:ℕ in atTop,
    (4*w)^10≤(scale w)^9 ∧
    NativePrinted.leafThreshold (scale w) (scale w/(4*w)).log2<M (gridSide w) w ∧
    (2^NativePrinted.exponent (scale w/(4*w)).log2 0)^1000≤scale w:=by
  filter_upwards [printed_size 16,vertices_grow (4^10),scale_wires,grid_side_growth 1,eventually_ge_atTop 2] with w large dim wires growth big
  let D':=D (gridSide w);let m:=M (gridSide w) w;let s:=scale w;let lam:=(s/(4*w)).log2
  have wdim:w≤D'^2:=growth.2
  have Ds:D'*w≤s:=wires.1.trans (Nat.le_add_left ..)
  have nz:0<D':=by have h:4^10≤D':=dim;omega
  have power:4^10*w≤D'^9:=by
    have use:=Nat.mul_le_mul dim wdim
    have iter:D'^3≤D'^9:=Nat.pow_le_pow_right nz (by decide)
    nlinarith only [use,iter]
  have deg:(4*w)^10≤s^9:=by
    apply LE.le.trans _ (Nat.pow_le_pow_left Ds 9)
    rw [mul_pow,mul_pow]
    nlinarith only [Nat.mul_le_mul_right (w^9) power]
  have root:4≤Nat.sqrt lam:=Nat.le_sqrt.mpr large
  have mpos:2≤m:=big.trans ((Nat.le_mul_of_pos_left w nz).trans wires.1)
  have cap:s≤2*m:=wires.2.2
  have live:NativePrinted.leafThreshold s lam<m:=by
    change (s+Nat.sqrt lam-1)/Nat.sqrt lam<m
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    obtain ⟨j,ej⟩:=Nat.exists_eq_add_of_le mpos
    obtain ⟨r,er⟩:=Nat.exists_eq_add_of_le root
    have after:s≤2*(2+j):=cap.trans_eq (congrArg (2*·) ej)
    have pre:s+Nat.sqrt lam≤m*Nat.sqrt lam:=by rw [ej,er];nlinarith only [after,Nat.zero_le (j*r),Nat.zero_le j,Nat.zero_le r]
    have nonzero:0<s+Nat.sqrt lam:=by omega
    omega
  let a:=NativePrinted.exponent lam 0
  have sides:2^a≤2^a*64^(2*a):=Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  exact ⟨deg,live,(Nat.pow_le_pow_left sides 1000).trans ((NativePhysicalSlots.File.active_grid s (4*w) 0 m ((by decide:0<16).trans_le large) live).1.trans (Nat.div_le_self ..))⟩

theorem empty_first_guard (b:ℕ):∀ᶠ w:ℕ in atTop,b*D (gridSide w)+1≤b+2*w:=by
  filter_upwards [grid_side_growth b,eventually_ge_atTop 1] with w h pos
  omega

end Paper7.DenseGridPrice.Physical
#print axioms Paper7.DenseGridPrice.Physical.active_root
#print axioms Paper7.DenseGridPrice.Physical.empty_first_guard
