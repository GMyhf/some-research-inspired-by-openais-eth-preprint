import Paper7.AlgebraPrintedCopies
import Paper7.AlgebraActiveCells
import Paper7.OrdinaryMenuMarkerGrowth

/-! The leading constant is eighteen for the unmodified physical source.
The explicit reciprocal parameter bounds the centered-cell error before
any unit fillers are placed. It survives restriction to positive pins and
projection to the active D word. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore
open PhysicalCells SourceUnions DefinitionalCNF HCPermissions OrdinaryPermissions
open scoped Classical
variable {N K:ℕ} (root:Fin N) (seed:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)
theorem raw_density (v:ℕ) (large:2≤N) (copies:v*(180000*(Nat.clog 2 N+1)+18)≤K):
    v*(2*lengthSum (F root seed))≤(18*v+1)*PhysicalCells.P (N:=N) (K:=K):=by
  let E:=N*(N-1)
  have rel:(N+1)^2≤10*E:=by
    have e:N-1+1=N:=by omega
    have f:N-2+2=N:=by omega
    have z:=Nat.zero_le ((N-1)*(N-2))
    unfold E;nlinarith only [e,f,z,large,sq_nonneg (N-2:ℤ)]
  have h:=physical_size root seed
  have a:=base_cost root
  have cost:6*lengthSum (HamiltonianPorts.formula (HCSwitch.loopless N) root)+18*E≤E*(180000*(Nat.clog 2 N+1)+18):=by
    have bound:=Nat.mul_le_mul_right (Nat.clog 2 N+1) rel
    nlinarith only [a,bound]
  have scaled:=Nat.mul_le_mul_left v cost
  have cap:=Nat.mul_le_mul_left E copies
  have together:v*(6*lengthSum (HamiltonianPorts.formula (HCSwitch.loopless N) root)+18*E)≤E*K:=by
    apply scaled.trans;simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using cap
  rw [PhysicalCells.pin_dimension,PhysicalCells.edge_dimension] at h ⊢
  have final_:=Nat.mul_le_mul_left (2*v) h
  change v*(2*_)≤(18*v+1)*(E*K)
  change 2*v*_≤2*v*(3*_+9*(E+E*K)) at final_
  nlinarith only [final_,together]

theorem scaled_copies (v:ℕ) (large:1000000*(v+1)≤Nat.clog 2 N):
    v*(180000*(Nat.clog 2 N+1)+18)≤printedK N:=by
  let x:=Real.logb 2 (N+2:ℕ);let L:ℝ:=Nat.clog 2 N
  have x0:0≤x:=Real.logb_nonneg (by norm_num:1<(2:ℝ)) (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) N])
  have up:Nat.clog 2 N≤⌈x⌉₊:=by
    dsimp only [x];rw [←show ((2:ℕ):ℝ)=(2:ℝ) from rfl,Real.natCeil_logb_natCast]
    exact Nat.clog_mono_right _ (by omega)
  have lv:L≤(⌈x⌉₊:ℝ):=by dsimp only [L];exact_mod_cast up
  have cx:=Nat.ceil_lt_add_one x0
  have h:1000000*((v:ℝ)+1)≤L:=by dsimp only [L];exact_mod_cast large
  have a0:=Nat.cast_nonneg (α:=ℝ) v
  have half:0≤L/2:=by linarith
  have squared:(L/2)^2≤x^2:=(sq_le_sq₀ half x0).mpr (by linarith)
  have plus:180000*(L+1)+18≤200000*L:=by linarith
  have sc: (v:ℝ)*(180000*(L+1)+18)≤x^2:=by
    have t:=mul_le_mul_of_nonneg_left plus a0
    have b:=mul_nonneg (show 0≤L by linarith) (show 0≤L-800000*v by linarith)
    nlinarith only [t,b,squared]
  have sky:x^2≤(printedK N:ℝ):=Nat.le_ceil _
  dsimp only [L] at sc;exact_mod_cast sc.trans sky

theorem leading (v:ℕ) (large:2≤N) (level:1000000*(v+1)≤Nat.clog 2 N) (root:Fin N)
    (seed:HCPermissions.P (K:=printedK N) (HCSwitch.loopless N)→Bool):
    v*(2*lengthSum (F root seed))≤(18*v+1)*PhysicalCells.P (N:=N) (K:=printedK N):=
  raw_density root seed v large (scaled_copies v level)

theorem cell_eps {t D M Δ x:ℕ} (d:0<D) (tpos:0<t) (room:2*t^2*D^2*Δ≤M)
    (collision:((x:ℚ)-(M:ℚ)/D)^2≤2*M*Δ):t*(D*x)≤(t+1)*M:=by
  have tp:0<(t:ℚ):=by exact_mod_cast tpos
  have dp:0<(D:ℚ):=by exact_mod_cast d
  have mp:0≤(M:ℚ):=Nat.cast_nonneg _
  have scale:(2:ℚ)*t^2*D^2*Δ≤M:=by exact_mod_cast room
  have original:=mul_le_mul_of_nonneg_right collision (sq_nonneg ((t:ℚ)*D))
  have bound:(2*(M:ℚ)*Δ)*((t:ℚ)*D)^2≤(M:ℚ)^2:=by nlinarith only [mul_le_mul_of_nonneg_left scale mp]
  have eq_:(((x:ℚ)-M/D)*((t:ℚ)*D))^2=((x:ℚ)-M/D)^2*((t:ℚ)*D)^2:=mul_pow ..
  have squared:=eq_.le.trans (original.trans bound)
  have cap:((x:ℚ)-M/D)*((t:ℚ)*D)≤M:=by
    by_contra! bad;have prod:=mul_pos (sub_pos.mpr bad) (show 0<((x:ℚ)-M/D)*((t:ℚ)*D)+M by linarith);nlinarith only [prod,squared]
  field_simp [dp.ne'] at cap
  exact_mod_cast (show (t:ℚ)*(D*x)≤(t+1)*M by nlinarith only [cap])

variable {E X U W J:Type} [Fintype E] [Fintype X] [Fintype U] [DecidableEq U] [Nonempty U]
  [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J]
omit [Nonempty U] in
theorem projection (embed:X↪E) (L:E→U) (split:U≃W×J) (t:ℕ) (positive:0<t) (bound:ℕ)
    (cells:∀z,t*(Fintype.card U*size L z)≤bound) (w:W):
    t*(Fintype.card W*size (fun p=>(split (L (embed p))).1) w)≤bound:=by
  let cap:=bound/t
  have divs:∀z,Fintype.card U*size L z≤cap:=fun z=>(Nat.le_div_iff_mul_le positive).mpr ((Nat.mul_comm ..).trans_le (cells z))
  have old:=ActiveCells.forget split L cap divs w
  let pin:{p:X//(split (L (embed p))).1=w}↪{e:E//(split (L e)).1=w}:=⟨fun p=>⟨embed p,p.property⟩,fun p q h=>Subtype.ext (embed.injective (congrArg Subtype.val h))⟩
  have keep:=Nat.mul_le_mul_left (Fintype.card W) (Fintype.card_le_of_embedding pin)
  have paid:=Nat.mul_le_mul_left t (keep.trans old)
  exact paid.trans (Nat.mul_div_le bound t)
end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.leading
#print axioms Paper7.OrdinaryMenuCore.cell_eps
#print axioms Paper7.OrdinaryMenuCore.projection
