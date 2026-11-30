import Paper7.NativeMersenneBudgetNumbers
import Paper7.NativeMersenneBudgetGeometry

/-! The complete degree-and-weight menu at the chart point one, for
every three-volume template. Both estimates have constants independent
of all padding, the maximum degree, and the number of vertices. -/
noncomputable section
namespace Paper7.NativeMersenne.Budget
open NativePhysicalSlots.Packing NativeModeCount NativePole NativePackets NativeCauchy
open scoped BigOperators

theorem gap_one (a:ℕ) (ha:0<a):gap (origin a) (rootPoint a)=-1:=by
  have h:node (origin a) (rootPoint a)=1:=(actual_chart a ha).1
  unfold node gap at h;unfold gap;omega

def point (u:ℕ) (pos:0<u):NativeMesh.Points (2*u) u:=
  ⟨rootPoint (2*u),by
   have g:=gap_one (2*u) (by omega)
   refine ⟨?_,?_⟩
   · intro eq;rw [eq] at g;simp [gap] at g
   · rw [NativePole.level_odd (by rw [g];norm_num:Odd (gap (origin (2*u)) (rootPoint (2*u))))];exact pos⟩

theorem printed_point (M u p:ℕ) (pos:0<u):
    NativeMesh.value (point u pos)=1 ∧ NativePole.level (origin (2*u)) (point u pos).val=0 ∧
    NativeBudget.scale (point u pos)=side u ∧ p+NativeBudget.extra M (point u pos)=width M u p:=by
  have chart:=actual_chart (2*u) (by omega)
  have z:NativePole.level (origin (2*u)) (point u pos).val=0:=by apply NativePole.level_odd;rw [show (point u pos).val=rootPoint (2*u) from rfl,gap_one _ (by omega)];norm_num
  have scale:NativeBudget.scale (point u pos)=side u:=by rw [NativeBudget.scale,z,pow_zero,Nat.div_one];rfl
  refine ⟨?_,z,scale,?_⟩
  · change ((node (origin (2*u)) (rootPoint (2*u)):ℤ):ℚ)=1;rw [chart.1];norm_num
  · rw [NativeBudget.extra,scale,width];omega

theorem exponent_bound (B K U n M c:ℕ) (uPos:0<U) (kp:0<K) (size:B*K≤3*M)
    (precision:n*U^2≤c*M*K):
    ((U:ℝ)/K)*n+2*((B*2:ℕ):ℝ)/((U:ℝ)/K)≤((c:ℝ)+12)*M/U:=by
  have up:(0:ℝ)<U:=by exact_mod_cast uPos
  have kpos:(0:ℝ)<K:=by exact_mod_cast kp
  have p:(n:ℝ)*(U:ℝ)^2≤c*M*K:=by exact_mod_cast precision
  have sp:(B:ℝ)*K≤3*M:=by exact_mod_cast size
  have first_:((U:ℝ)/K)*n≤(c:ℝ)*M/U:=by field_simp [up.ne',kpos.ne'];nlinarith only [p]
  have second:2*((B*2:ℕ):ℝ)/((U:ℝ)/K)≤12*M/U:=by push_cast;field_simp [up.ne',kpos.ne'];nlinarith only [sp]
  calc _≤(c:ℝ)*M/U+12*M/U:=add_le_add first_ second
       _=_:=by ring

def coord (u:ℕ) (pos:0<u):Fin (2*u):=⟨0,by omega⟩
abbrev RootMenu (tag:Fin M→Class (2*u)) (pos:0<u) (p:ℕ):=
  PrintedMenu (labelAt tag (coord u pos)) 0 (width M u p-1) M

theorem template (M u p c:ℕ) (tag:Fin M→Class (2*u)) (large:4≤u) (mp:0<M)
    (cap:packets tag*side u≤3*M) (start:p≤c*M):
    let X:=RootMenu tag (show 0<u by omega) p
    24*M*side u≤width M u p*u ∧ width M u p*u≤(c+40)*M*side u ∧
    (2:ℝ)^((M:ℝ)/(32*radius u))≤Fintype.card X ∧
    (Fintype.card X:ℝ)≤Real.exp (((4*c+172:ℕ):ℝ)*M/radius u):=by
  let up:0<u:=by omega
  let S:=labelAt tag (coord u up);let B:=packets tag;let Q:=Fintype.card (Picked S)
  let k:=slice u;let K:=side u;let U:=radius u;let w:=width M u p
  have Upos:0<U:=Nat.zero_lt_succ _
  have Kpos:0<K:=Nat.two_pow_pos _
  obtain ⟨count,geo⟩:=geometry tag (coord u up)
  change 64*Q=63*B at count
  obtain ⟨small,fit,rows,fee,room,ex,lo,hi⟩:=affordable M B Q u p c large mp geo cap (by omega) start
  have lower:=menu S small room fit rows fee
  change 2^(Q*k)≤Fintype.card (RootMenu tag up p) at lower
  refine ⟨lo,hi,?_,?_⟩
  · have ups:(0:ℝ)<U:=by exact_mod_cast Upos
    have ex_:(M:ℝ)/(32*U)≤(Q*k:ℕ):=by
      apply (div_le_iff₀ (by positivity)).mpr
      have h:M≤Q*k*(32*U):=ex.trans_eq (Nat.mul_comm ..)
      exact_mod_cast h
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) ex_).trans (by rw [Real.rpow_natCast];exact_mod_cast lower)
  · have positive:(0:ℝ)<(U:ℝ)/K:=div_pos (Nat.cast_pos.mpr Upos) (Nat.cast_pos.mpr Kpos)
    apply (original_count ((U:ℝ)/K) positive S 0 (w-1) M).trans
    apply Real.exp_le_exp.mpr
    have su:U^2≤4*u:=(square u large).2.1
    have pr:(w-1)*U^2≤(4*c+160)*M*K:=by
      have h:=Nat.mul_le_mul (Nat.sub_le w 1) su
      change w*u≤(c+40)*M*K at hi
      nlinarith only [h,hi]
    have done_:=exponent_bound B K U (w-1) M (4*c+160) Upos Kpos cap pr
    change ((U:ℝ)/K)*(w-1:ℕ)+2*((B*2:ℕ):ℝ)/((U:ℝ)/K)≤((4*c+172:ℕ):ℝ)*M/U
    convert done_ using 1
    push_cast
    ring

end Paper7.NativeMersenne.Budget
#print axioms Paper7.NativeMersenne.Budget.printed_point
#print axioms Paper7.NativeMersenne.Budget.template
