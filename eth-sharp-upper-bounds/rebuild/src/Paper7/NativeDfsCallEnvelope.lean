import Paper7.NativeDfsCursorEnvelope
/-! The number of actual stack instructions at a node, including all
control, prefix and return instructions, is absorbed into the original
geometric charge. No word width or coefficient count occurs in the
multiplicity of recursive calls. -/
noncomputable section
namespace Paper7.NativeDfsActive.Rate
open NativeDfsControl.StackFile Control Meter NativePrinted NativeDfsSchedule NativeDfsBudget.Masked.Runtime
open CircuitLanguages.Preparation ReductionLanguages

noncomputable def top (z:Parent):ℕ:=by classical exact Finset.univ.sup (fun t:z.points=>(NodePoint.mk z t).bank.end_)
theorem below_top (z:Parent) (t:z.points):(NodePoint.mk z t).bank.end_≤top z:=by
  classical
  exact Finset.le_sup (f:=fun x:z.points=>(NodePoint.mk z x).bank.end_) (Finset.mem_univ t)

def probes (z:Parent):ℕ:=1+z.site.E*(2*2^z.site.a-1)
def counted (z:Parent) (child:ℕ):ℕ:=1+(z.order.length*pointRate (probes z) (top z) child+2)

theorem orderSize (z:Parent):z.order.length≤2*2^z.site.a:=by
  unfold Parent.order;rw [List.length_ofFn,←pow_succ']
  exact (List.length_filter_le ..).trans List.length_finRange.le

theorem stage_cost (len q B n:ℕ):1+(len*pointRate q B n+2)≤139*(len+1)*(q+1)*(B+1)*(n+1):=by
  have c:cursorRate n≤130*(n+1):=by unfold cursorRate;omega
  have p:probeRate B n≤133*(B+1)*(n+1):=by unfold probeRate;nlinarith only [Nat.mul_le_mul_left B c]
  have a:pointRate q B n≤136*(q+1)*(B+1)*(n+1):=by unfold pointRate;nlinarith only [Nat.mul_le_mul_left q p]
  let P:=(q+1)*(B+1)*(n+1)
  have pp:0<P:=by dsimp only [P];positivity
  have b:pointRate q B n≤136*P:=by simpa only [P,Nat.mul_assoc] using a
  calc _≤(136*len+3)*P:=by nlinarith only [Nat.mul_le_mul_left len b,pp]
       _≤(139*(len+1))*P:=Nat.mul_le_mul_right _ (by omega)
       _=_:=by unfold P;ring

def lifted (C c s:ℕ):=278*(2*(C*s)+1)*(1+2*(C*s)^2+1)*(polynomial C c s+1)

theorem fixed (C c:ℕ):PolyBound (lifted C c):=by
  unfold lifted polynomial
  repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul

noncomputable def clock (K s l depth:ℕ):ℕ:=⌊(2:ℝ)^((K:ℝ)*share s l depth)⌋₊

theorem one_clock (K s l j:ℕ):1≤clock K s l j:=by
  apply Nat.le_floor;rw [Nat.cast_one];apply Real.one_le_rpow (by norm_num);unfold share;positivity

theorem summable (C c:ℕ):∃K:ℕ,∀(z:Parent),
    Depth.threshold C≤(z.site.scale/z.site.delta).log2→8^z.site.depth*z.site.E≤C*z.site.scale→
    z.p≤cap C c z.site.scale (z.site.scale/z.site.delta).log2 z.site.depth→
    counted z (clock K z.site.scale (z.site.scale/z.site.delta).log2 (z.site.depth+1))≤clock K z.site.scale (z.site.scale/z.site.delta).log2 z.site.depth:=by
  obtain ⟨A,e,hA⟩:=fixed C c
  let H:=27*C*(A+e);let K:=2*(H+exponentFee C c)
  refine ⟨K,?_⟩;intro z
  let s:=z.site;let l:=(s.scale/s.delta).log2;let j:=s.depth;let v:=share s.scale l j
  let n:=clock K s.scale l (j+1);let F:=polynomial C c s.scale
  let e1:=(2:ℝ)^((exponentFee C c:ℝ)*v);let e2:=(2:ℝ)^((K:ℝ)*share s.scale l (j+1))
  intro large path old
  have lg:0<l:=by have h:=s.large;omega
  have sp:0<s.scale:=s.pos.trans_le (consistent z)
  have nz:s.scale/s.delta≠0:=by intro h;dsimp only [l] at lg;rw [h] at lg;contradiction
  have ls:l≤s.scale.log2:=(Nat.le_log2 sp.ne').mpr ((Nat.log2_self_le nz).trans (Nat.div_le_self ..))
  have down:=(Depth.original s.scale s.delta j s.E C large s.active path).2.2.2.2
  have ms:s.E≤C*s.scale:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide:0<8))).trans path
  have grid:2^s.a≤s.E:=(NativePhysicalSlots.File.active_grid s.scale s.delta j s.E lg s.active).2.2
  have pts:z.order.length≤2*(C*s.scale):=(orderSize z).trans (Nat.mul_le_mul_left 2 (grid.trans ms))
  have scans:probes z≤1+2*(C*s.scale)^2:=by
    unfold probes;have h:=Nat.mul_le_mul ms ((Nat.sub_le (2*2^s.a) 1).trans (Nat.mul_le_mul_left 2 (grid.trans ms)))
    nlinarith only [h]
  have small (t:z.points):((NodePoint.mk z t).bank.end_:ℝ)≤F*e1:=cursor_bound z C c large path old t
  have maximum:(top z:ℝ)≤F*e1:=by
    classical
    have h:top z≤⌊(F:ℝ)*e1⌋₊:=Finset.sup_le (fun t _=>Nat.le_floor (small t))
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by dsimp only [e1];positivity))
  have f1:1≤e1:=by apply Real.one_le_rpow (by norm_num);dsimp only [v,share];positivity
  have f2:1≤e2:=by apply Real.one_le_rpow (by norm_num);unfold share;positivity
  have child:(n:ℝ)≤e2:=Nat.floor_le (by positivity)
  have left:(top z:ℝ)+1≤((F:ℝ)+1)*e1:=by nlinarith only [maximum,f1]
  have right:(n:ℝ)+1≤2*e2:=by linarith
  have start:=stage_cost z.order.length (probes z) (top z) n
  have smaller:=Nat.mul_le_mul_right (top z+1) (Nat.mul_le_mul (Nat.mul_le_mul_left 139 (Nat.add_le_add_right pts 1)) (Nat.add_le_add_right scans 1))
  have expand:((counted z n:ℕ):ℝ)≤(lifted C c s.scale:ℝ)*e1*e2:=by
    have natbound:=start.trans (Nat.mul_le_mul_right (n+1) smaller)
    have realbound:((counted z n:ℕ):ℝ)≤139*(2*((C:ℝ)*s.scale)+1)*(1+2*((C:ℝ)*s.scale)^2+1)*((top z:ℝ)+1)*((n:ℝ)+1):=by exact_mod_cast natbound
    have tail:=mul_le_mul left right (by positivity) (by positivity)
    have hh:=mul_le_mul_of_nonneg_left tail (show 0≤139*(2*((C:ℝ)*s.scale)+1)*(1+2*((C:ℝ)*s.scale)^2+1) by positivity)
    unfold lifted;push_cast;change _≤278*(2*((C:ℝ)*s.scale)+1)*(1+2*((C:ℝ)*s.scale)^2+1)*((F:ℝ)+1)*e1*e2
    nlinarith only [realbound,hh]
  have pr:(lifted C c s.scale:ℝ)≤(2:ℝ)^((H:ℝ)*v):=
    (Nat.cast_le.mpr (hA s.scale)).trans (public_power sp lg ls down A e)
  apply Nat.le_floor
  apply expand.trans
  calc _≤(2:ℝ)^((H:ℝ)*v)*e1*e2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pr (by positivity)) (by positivity)
       _=(2:ℝ)^((K:ℝ)*v):=by
         dsimp only [e1,e2];rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ)),share_step]
         apply congrArg (fun a:ℝ=>(2:ℝ)^a);change _+(K:ℝ)*(v/2)=_;dsimp only [K];push_cast;ring

end Paper7.NativeDfsActive.Rate
#print axioms Paper7.NativeDfsActive.Rate.summable
