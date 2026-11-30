import Paper7.AlgebraPermissionPhysicalDecoder
import Paper7.AlgebraPermissionSwitchGrowth

/-! All decoder widths, constant-shift exponents, and Boolean gates fit
a polynomial in the original variables-plus-clauses size at the actual
printed D root. Quotient phases meet the prescribed logarithmic gain. -/

namespace Paper7.PermissionPhysicalCost

open NativePackets NativeNetwork NativeMesh NativeBudget NativeShadow TwoPrinted
open PermissionSchedule PermissionSwitchGrowth PermissionBlockCircuit PhysicalCells
open BinaryPanel (gateBudget)
open PermissionBudget (blocks)

def maxWidth (s : ℕ) := 1024*(s+1)^2

def polynomial (s : ℕ) :=
  let q := maxWidth s
  let G := gateBudget q
  q+G+2*s*((s+1)*(2+3*s*G)+(2+(s+1)*s*(s*(q+4)+q*(6*s+3)+2)*G))

theorem gates {p u q s : ℕ} (pu : p ≤ s) (us : u ≤ s) (power : 2^u ≤ s) (qbound : q ≤ maxWidth s) :
    q + gateBudget q + blocks p u * price u q ≤ polynomial s := by
  have panels : gateBudget q ≤ gateBudget (maxWidth s) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : q+1≤maxWidth s+1) _)
  have num : blocks p u ≤ 2*s := (Nat.div_le_self ..).trans (by omega)
  unfold polynomial price
  dsimp only
  gcongr

theorem phases {p u s : ℕ} (hp : 0 < p) (hu : 0 < u) (low : 3*p ≤ s) (high : s ≤ 19*p)
    (value : u = appendixDepth s) :
    (1+blocks p u)*Nat.clog 2 (p+1) ≤ 786432*p := by
  have es : Nat.clog 2 (p+1) ≤ Nat.clog 2 s := Nat.clog_mono_right 2 (by omega)
  have plain : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le
  have val : u = Nat.clog 2 s / 131072 := value
  have small : u ≤ p := by omega
  have lg : Nat.clog 2 (p+1) ≤ 262144*u := by omega
  have remain : blocks p u*u ≤ p+u-1 := Nat.div_mul_le_self .. 
  have count : (1+blocks p u)*u ≤ 3*p := by rw [Nat.add_mul,one_mul]; omega
  calc
    _ ≤ (1+blocks p u)*(262144*u) := Nat.mul_le_mul_left _ lg
    _ = 262144*((1+blocks p u)*u) := by ring
    _ ≤ 262144*(3*p) := Nat.mul_le_mul_left _ count
    _ = _ := by ring

variable {N : ℕ} {S R : Type} [CommRing S] [CommRing R]
  (root : Fin N) (seed : Pins N → Bool)

set_option exponentiation.threshold 5000 in
theorem printed (large : 200000 ≤ Nat.clog 2 N) (hN : 2 ≤ N)
    (G : Frozen S (PermissionBudget.Net (R := R) root seed)) (A : G.a = 2*G.u)
    (U : G.u = appendixDepth (PermissionSchedule.size root seed)) (t : G.Point) :
    let s := PermissionSchedule.size root seed
    let p := PermissionBudget.width N (printedK N)
    let q := G.index (PermissionSchedule.n root) t + 1
    q ≤ maxWidth s ∧ (∀ j ≤ G.u, NativeComplexity.shiftWeight j ≤ s) ∧
    q + gateBudget q + blocks p G.u * price G.u q ≤ polynomial s ∧
    (1+blocks p G.u)*Nat.clog 2 (p+1) ≤ 786432*p := by
  let s := PermissionSchedule.size root seed
  let n := PermissionSchedule.n root
  let p := PermissionBudget.width N (printedK N)
  let M := wires G.F.P
  have ns : n ≤ s := Nat.le_add_right _ _
  have hpin := (PermissionPacking.original_size root seed).1
  change 3*p ≤ n at hpin
  have hp : 0 < p := by
    change 0 < PhysicalCells.P (N:=N) (K:=printedK N)
    rw [pin_dimension,edge_dimension]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (PrintedWidths.positive_copies _)
  have dense := printed_density root seed large
  have high : s ≤ 19*p := (shape root seed hN).2.trans dense
  have mass : M ≤ 19*p := by
    dsimp only [M]
    rw [wire_count]
    change Fintype.card (CNFCloning.Position (Host root seed) × Bool) ≤ _
    rw [Fintype.card_prod,Fintype.card_bool,positions,Nat.mul_comm]
    exact dense
  have ds := appendix s (by omega)
  have sizeBase : 64^G.u ≤ s := by
    have up : appendixSize s ≤ (appendixSize s)^4000 := Nat.le_self_pow (by decide) _
    exact U ▸ up.trans ds.2
  have two : 2^G.u ≤ s := (Nat.pow_le_pow_left (by decide : 2≤64) _).trans sizeBase
  have us : G.u ≤ s := Nat.lt_two_pow_self.le.trans two
  have hs : height M G.u ≤ 58*s := (Nat.div_le_self ..).trans (by omega)
  have scaleCap : scale t ≤ s := calc
    _ ≤ 2^G.a := Nat.div_le_self .. 
    _ = (4:ℕ)^G.u := by rw [A,pow_mul]; rfl
    _ ≤ 64^G.u := Nat.pow_le_pow_left (by decide) _
    _ ≤ s := sizeBase
  have axes : G.a+1 ≤ 3*(s+1) := by omega
  have factor := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hs) scaleCap
  have other := Nat.mul_le_mul (Nat.mul_le_mul_left 8 mass) axes
  have qbound : G.index n t + 1 ≤ maxWidth s := by
    change n+(8*height M G.u*scale t+8*M*(G.a+1))+1 ≤ 1024*(s+1)^2
    have scaled : p*(s+1) ≤ s*(s+1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith only [factor,other,scaled,ns]
  refine ⟨qbound,fun j jh => ?_,gates (by omega) us two qbound,phases hp G.hu (by omega) high U⟩
  rw [NativeComplexity.shiftWeight_eq]
  exact (Nat.sub_le ..).trans ((Nat.pow_le_pow_right (by decide) jh).trans two)

#print axioms gates
#print axioms phases
#print axioms printed

end Paper7.PermissionPhysicalCost
