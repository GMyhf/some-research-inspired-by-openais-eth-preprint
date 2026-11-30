import Paper7.NativeGraphPacketPlacement
import Paper7.AlgebraPermissionUniversalBundleLabels

/-! The actual largest observed ordered class is rounded up to a
multiple of the physical side. The source collision and two packing
inequalities yield the printed three-times-edge budget. -/
namespace Paper7.NativePhysicalSlots.Packing
open MainLayout MainConditional PermissionUniversalBundleLabels SourceSeats
variable {a E:ℕ}

def fiber (tag:Fin E→Class a) (c:Class a):{i:Fin E//tag i=c}≃Fin (load tag c) where
  toFun i:=ordinal (classMask tag c) i.val (by simp [classMask,i.property])
  invFun j:=⟨physical (classMask tag c) j,of_decide_eq_true (occupied _ j)⟩
  left_inv i:=Subtype.ext (occupied_ordinal ..)
  right_inv j:=ordinal_occupied .. 
theorem original_load (x y:Fin E→Label a) (c:Class a):
    load (fun e=>(x e,y e)) c=SourceFilling.load x y c.1 c.2:=by
  rw [←Fintype.card_fin (load ..),←Fintype.card_congr (fiber (fun e=>(x e,y e)) c)]
  apply Fintype.card_congr;apply Equiv.subtypeEquivRight;intro i;exact Prod.ext_iff

theorem single_bound (x E C delta:ℕ) (pos:0<C)
    (v:((x:ℚ)-E/C)^2≤2*E*delta) (density:2*C^2*delta≤E):C*x≤2*E:=by
  have cp:(0:ℚ)<C:=by exact_mod_cast pos
  have dense_:(2:ℚ)*(C:ℚ)^2*delta≤E:=by exact_mod_cast density
  have high:=mul_le_mul_of_nonneg_right v (sq_nonneg (C:ℚ))
  have eq:((x:ℚ)-E/C)^2*C^2=(C*x-E)^2:=by field_simp [ne_of_gt cp]
  rw [eq] at high
  have root:=mul_le_mul_of_nonneg_right dense_ (Nat.cast_nonneg (α:=ℚ) E)
  by_contra! bad
  have bad_:(2:ℚ)*E<C*x:=by exact_mod_cast bad
  nlinarith only [high,root,mul_pos (sub_pos.mpr bad_) (mul_pos cp (by nlinarith only [bad_,Nat.cast_nonneg (α:=ℚ) E]:0<(x:ℚ)))]

theorem pad_lt (tag:Fin E→Class a):copies tag*2^a<peak tag+2^a:=by
  have h:=Nat.div_mul_le_self (peak tag+2^a-1) (2^a)
  change (peak tag+2^a-1)/2^a*2^a<peak tag+2^a;have:=Nat.two_pow_pos a;omega

theorem volume (tag:Fin E→Class a) (delta:ℕ)
    (collision:∀c,((load tag c:ℚ)-E/classes a)^2≤2*E*delta)
    (density:2*(classes a)^2*delta≤E) (axis:2^a*classes a≤E):
    packets tag*2^a≤3*E:=by
  let N:=classes a;let L:=2^a
  have positive:0<N:=by dsimp [N,classes,W];positivity
  have any_ (u:Fin N):load tag ((number a).symm u)≤(2*E)/N:=
    (Nat.le_div_iff_mul_le positive).mpr ((Nat.mul_comm _ N) ▸ single_bound _ E N delta positive (collision _) density)
  have high:peak tag≤(2*E)/N:=Finset.sup_le (fun z _=>any_ z)
  have bound_:peak tag*N≤2*E:=(Nat.le_div_iff_mul_le positive).mp high
  have h:copies tag*L≤peak tag+L:=(pad_lt tag).le
  change N*copies tag*L≤3*E
  calc N*copies tag*L=(copies tag*L)*N:=by ring
       _≤(peak tag+L)*N:=Nat.mul_le_mul_right _ h
       _≤3*E:=by rw [Nat.add_mul];change L*N≤E at axis;omega
end Paper7.NativePhysicalSlots.Packing
#print axioms Paper7.NativePhysicalSlots.Packing.volume
