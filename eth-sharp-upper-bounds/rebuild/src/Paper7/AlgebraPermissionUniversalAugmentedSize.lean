import Paper7.AlgebraPermissionUniversalAuxPorts
import Paper7.AlgebraPermissionUniversalLinearAllocation

/-! The measured list itself supplies the U5b parameters. The bundle
degree, lengths, linear physical bound, selected logarithm, and both
old-column range conditions all follow on the chosen odd path scale. -/
namespace Paper7.PermissionUniversalAugmentedSize
open DefinitionalCNF CNFCloning PermissionUniversalAuxCNF PermissionUniversalAuxPorts PermissionUniversalLinearSize
  PermissionUniversalSchedule
open scoped Classical
attribute [local instance] Classical.propDecidable
variable {V:Type} [Fintype V] (F:CNF V)

def pairs (n:ℕ):ℕ:=(n+2)/2
def length_ (n:ℕ):ℕ:=2*pairs n+1
theorem selected (n:ℕ):n+2≤length_ n ∧ length_ n≤n+3 ∧ Odd (length_ n) ∧
    ∀q:ℕ,n+2≤q → Odd q → length_ n≤q:=by
  unfold length_ pairs;refine ⟨by omega,by omega,⟨_,rfl⟩,?_⟩
  rintro q h ⟨j,rfl⟩;omega

noncomputable abbrev old:=Fintype.card (Position F)
noncomputable abbrev s0:=Fintype.card V+F.length
noncomputable abbrev s1 (n:ℕ):=Fintype.card (Var F (pairs n))+(actual F (pairs n)).length
noncomputable abbrev m1 (n:ℕ):=2*Fintype.card (Position (actual F (pairs n)))
noncomputable abbrev lm (n:ℕ):=exp (s1 F n) (m1 F n)
noncomputable abbrev m (n:ℕ):=mass (lm F n)
def degree_ (n:ℕ):ℕ:=4*length_ n-2

theorem measurements (n:ℕ):s1 F n=s0 F+5*(old F*pairs n) ∧ m1 F n=degree_ n*old F:=by
  have h:=PermissionUniversalAuxCNF.size F (pairs n)
  constructor
  · dsimp [s1,s0,old];rw [h.1,h.2];ring
  · have d:degree_ n=8*pairs n+2:=by dsimp [degree_,length_];omega
    dsimp [m1,old];rw [measured,d];ring

theorem actual (n:ℕ) (positive:0<old F) (many:n≤old F):
    degree_ n^2≤m F n ∧ 2*(length_ n*old F)≤m F n ∧ m1 F n≤m F n ∧
    Nat.clog 2 (m F n+s1 F n-m1 F n)=lm F n ∧
    m F n≤(3*(2^131072+2*constant))*(s0 F+13*(old F*n)+15*old F+2):=by
  have rates:=prices (s1 F n) (m1 F n)
  have meas:=measurements F n
  have chosen:=selected n
  have lower:2≤length_ n:=by omega
  have upper:length_ n≤old F+3:=by omega
  have dpos:0<degree_ n:=by dsimp [degree_];omega
  have mpos:0<m1 F n:=by rw [meas.2];exact Nat.mul_pos dpos positive
  have cap:=degree (old F) (length_ n) lower upper positive
  change degree_ n^2≤64*(degree_ n*old F+1) at cap
  have mscale:128*m1 F n≤m F n:=rates.2.1
  have used:2*length_ n≤degree_ n:=by dsimp [degree_];omega
  have e:2*(m1 F n/2)=m1 F n:=by dsimp [m1];omega
  have base_:base (s1 F n) (m1 F n)≤s0 F+13*(old F*n)+15*old F+2:=by
    unfold base;rw [meas.1,meas.2]
    have eq:degree_ n=8*pairs n+2:=by dsimp [degree_,length_];omega
    rw [eq];have hc:pairs n≤n+1:=by unfold pairs;omega
    nlinarith only [Nat.mul_le_mul_left (old F) hc]
  refine ⟨cap.trans (by rw [←meas.2];omega),?_,by omega,source_log _ _ e,?_⟩
  · have b:=Nat.mul_le_mul_right (old F) used
    rw [←meas.2] at b;rw [←Nat.mul_assoc];omega
  · exact rates.2.2.2.trans (Nat.mul_le_mul_left _ base_)

#print axioms selected
#print axioms measurements
#print axioms actual
end Paper7.PermissionUniversalAugmentedSize
