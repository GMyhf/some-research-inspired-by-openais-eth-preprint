import Paper7.NativeDfsPointRate

/-! The original root-precision-one request at an active node has both
of the claimed bounds on its actual dyadic mesh. The original scale,+edge count and level schedule are retained in both inequalities. -/
namespace Paper7.NormalBarrier.RootPrecision
open NativePrinted NativeMesh NativeBudget NativeDfsActive NativeDfsActive.Rate

def requested {a u : ℕ} (M : ℕ) (t : Points a u) : ℕ := 1+extra M t

theorem printed {a u : ℕ} (M : ℕ) (t : Points a u) :
    requested M t=1+8*((3*M+u-1)/u)*(2^a/2^(NativePole.level (NativePackets.origin a) t.val))+8*M*(a+1) := by
  unfold requested extra height scale
  omega

theorem lower {a u : ℕ} (M : ℕ) (t : Points a u) :
    24*M*scale t≤requested M t*u := by
  have upos:0<u:=(Nat.zero_le _).trans_lt t.property.2
  have h:=Nat.mul_le_mul_right (8*scale t) (height_budget (M:=M) upos)
  calc
    _ =(3*M)*(8*scale t):=by ring
    _ ≤(height M u*u)*(8*scale t):=h
    _ =(8*height M u*scale t)*u:=by ring
    _ ≤requested M t*u:=Nat.mul_le_mul_right u (by unfold requested extra;omega)

theorem interval {l j : ℕ} (t : Points (exponent l j) (levels l j)) :
    2^(exponent l j-levels l j)≤scale t := by
  have eq_:exponent l j-levels l j=previous l j+levels l j := by rw [grow];omega
  rw [eq_,pow_add]
  exact Rate.interval t

theorem two_sided {C c s l j M : ℕ} (pos:0<l) (on_:leafThreshold s l<M)
    (down:(2^j)^3<C*l.sqrt) (um:levels l j≤M)
    (t:Points (exponent l j) (levels l j)) :
    24*M*scale t≤requested M t*levels l j ∧
      requested M t*levels l j≤pointFactor C c*M*scale t := by
  refine ⟨lower M t,?_⟩
  have initial:1≤cap C c s l j:=by
    have positive:0<cap C c s l j:=by unfold cap;positivity
    exact positive
  exact nominal pos on_ down um initial t

end Paper7.NormalBarrier.RootPrecision
#print axioms Paper7.NormalBarrier.RootPrecision.printed
#print axioms Paper7.NormalBarrier.RootPrecision.two_sided
