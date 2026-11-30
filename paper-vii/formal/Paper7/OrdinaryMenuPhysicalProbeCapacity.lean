import Paper7.OrdinaryMenuFiniteFormulas
import Paper7.AlgebraPhysicalCells
import Paper7.AlgebraPermissionModulusSchedule

/-! Every numerically prescribed probe ordinal fits in the real field on a
positive-dimensional original layout, including below an asymptotic cutoff.
Only the actual finite width-three CNF, old records and physical expanded
wire count enter the estimate. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
open PermissionModulusSchedule
theorem literal_volume (p:Formula):length_ p≤3*p.m:=
  ((places p).length_eq.trans (PhysicalCells.positions p.F)).le.trans (PhysicalCells.lengths p.F 3 p.three)

theorem scale_room (p:Formula) (v:ℕ) (records:s0 p≤v) (pos:0<ar p):
    let S:=2^Nat.clog 2 v
    16≤S ∧ 2^ar p≤S:=by
  let k:=Nat.clog 2 v
  let S:=2^k
  have cap:v≤S:=Nat.le_pow_clog (by decide : 1<2) v
  have one:1≤S:=Nat.two_pow_pos _
  have nle:p.m≤s0 p:=Nat.le_add_left _ _
  have count:=literal_volume p
  have shifted:lam p≤k+10:=by
    apply (Nat.clog_le_iff_le_pow (by decide:1<2)).mpr
    rw [pow_add]
    change 64*(s0 p+2*length_ p+2)≤S*1024
    omega
  change 0<2*(lam p/131072) at pos
  have k4:4≤k:=by omega
  have ka:ar p≤k:=by change 2*(lam p/131072)≤k;omega
  exact ⟨show 2^4≤2^k from Nat.pow_le_pow_right (by decide:0<2) k4,
    Nat.pow_le_pow_right (by decide:0<2) ka⟩

theorem wire_room (p:Formula) (v E:ℕ) (records:s0 p≤v) (pos:0<ar p)
    (balance:v+M0 p=E+s0 p):
    1+E*(2*2^ar p-1)≤2^degree (2^Nat.clog 2 v):=by
  let S:=2^Nat.clog 2 v
  let T:=S*S
  obtain ⟨large,side⟩:=scale_room p v records pos
  change 16≤S at large
  change 2^ar p≤S at side
  have cap:v≤S:=Nat.le_pow_clog (by decide:1<2) v
  have nle:p.m≤s0 p:=Nat.le_add_left _ _
  have occ:=literal_volume p
  change v+length_ p*2=E+s0 p at balance
  have e6:E≤6*S:=by omega
  have et:E≤T:=e6.trans (Nat.mul_le_mul_right S (by omega))
  have twice:2*S≤T:=Nat.mul_le_mul_right S (by omega)
  have slots:2*2^ar p-1+1≤T:=by omega
  have one:1≤T:=by omega
  have capS:S≤2^log_ S:=(Nat.le_max_right 2 S).trans (Nat.le_pow_clog (by decide) (edges S))
  have four:2^degree S=(2^log_ S)^4:=by unfold degree;rw [Nat.mul_comm,pow_mul]
  calc
    1+E*(2*2^ar p-1)≤T*(2*2^ar p-1)+T:=by
      have h:=Nat.mul_le_mul_right (2*2^ar p-1) et
      omega
    _=T*(2*2^ar p-1+1):=(Nat.mul_succ _ _).symm
    _≤T*T:=Nat.mul_le_mul_left T slots
    _=S^4:=by dsimp only [T];ring
    _≤(2^log_ S)^4:=Nat.pow_le_pow_left capS 4
    _=2^degree S:=four.symm
#print axioms literal_volume
#print axioms wire_room
end Paper7.OrdinaryMenuPublic.LiteralFiles.FiniteRoot
