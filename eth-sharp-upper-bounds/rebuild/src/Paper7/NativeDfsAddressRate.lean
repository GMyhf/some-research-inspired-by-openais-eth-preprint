import Paper7.NativeDfsPointRate
/-! The physical address cursor visits its rejected prefixes as well as
its accepted records. At each retained point the dyadic scale cancels
from the exponent of the actual rectangular traversal. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate
open NativeDfsBudget NativeDfsBudget.Masked NativePhysicalSlots NativePhysicalSlots.Packing
open NativePrinted NativeMesh NativeBudget

theorem scale_power {a u:ℕ} (t:Points a u) (d:Fin a)
    (level:d.val=NativePole.level (NativePackets.origin a) t.val):scale t=2^(a-d.val):=by
  change 2^a/2^(NativePole.level (NativePackets.origin a) t.val)=_
  rw [←level]
  have h:2^a=(2^(a-d.val):ℕ)*2^d.val:=by rw [←pow_add,Nat.sub_add_cancel d.isLt.le]
  rw [h,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

theorem cancel {u n D K E:ℕ} (pos:0<u) (dp:0<D) (fit:n*u≤K*E*D):
    let b:=Real.sqrt u/(D:ℝ)
    b*n+12*(E:ℝ)/((D:ℝ)*b)≤((K:ℝ)+12)*E/Real.sqrt u:=by
  let r:=Real.sqrt (u:ℝ)
  have hp:0<r:=Real.sqrt_pos.mpr (by exact_mod_cast pos)
  have hd:0<(D:ℝ):=by exact_mod_cast dp
  have sq:r*r=u:=Real.mul_self_sqrt (Nat.cast_nonneg _)
  have fit':(n:ℝ)*u≤(K:ℝ)*E*D:=by exact_mod_cast fit
  change r/D*n+12*E/(D*(r/D))≤(K+12)*E/r
  have denom:(D:ℝ)*(r/D)=r:=by field_simp
  rw [denom]
  have main:r/D*n≤(K:ℝ)*E/r:=by
    rw [le_div_iff₀ hp]
    calc _=(n:ℝ)*(r*r)/D:=by ring
         _≤_:=by rw [sq,div_le_iff₀ hd];exact fit'
  calc _≤(K:ℝ)*E/r+12*E/r:=add_le_add_right main _
       _=_:=by ring

theorem cursor {C c s l j E p:ℕ} (pos:0<l) (on_:leafThreshold s l<E)
    (down:(2^j)^3<C*l.sqrt) (um:levels l j≤E) (up:0<levels l j) (old:p≤cap C c s l j)
    (t:Points (exponent l j) (levels l j)) (tag:Fin E→Class (exponent l j)) (d:Fin (exponent l j))
    (level:d.val=NativePole.level (NativePackets.origin (exponent l j)) t.val)
    (space:packets tag*2^(exponent l j)≤3*E) (m:ℕ):
    let n:=p+extra E t-1;let colors:=packets tag*2^(d.val+1)
    (traffic (weights (on (symbols (labels tag) d) d.val) n) n m:ℝ)≤
      ((colors*n+1)*(m+2):ℕ)*Real.exp (((pointFactor C c:ℝ)+12)*E/Real.sqrt (levels l j)):=by
  let u:=levels l j;let D:=2^(exponent l j-d.val);let n:=p+extra E t-1
  let b:=Real.sqrt (u:ℝ)/(D:ℝ)
  have dp:0<D:=Nat.two_pow_pos _
  have bp:0<b:=div_pos (Real.sqrt_pos.mpr (by exact_mod_cast up)) (by exact_mod_cast dp)
  apply (charged tag d n m space b bp).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  have small:n*u≤pointFactor C c*E*D:=by
    have h:=nominal pos on_ down um old t
    rw [scale_power t d level] at h
    exact (Nat.mul_le_mul_right _ (Nat.sub_le ..)).trans h
  exact cancel up dp small

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.cursor
