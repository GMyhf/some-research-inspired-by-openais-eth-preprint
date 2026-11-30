import Paper7.OrdinaryMenuDiagonalHost
/-! The original clause-size schedule itself supplies the room for the
two placements. Even the hiding layout can place all old vertices in
one word class, since the quadratic target has enough fresh units. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal
open SourceSeats ExposureSeats NativeNetwork NativePackets NativeCauchy SourceFilling SourceHost
open scoped Classical
variable {E V R:Type} [Fintype E] [Fintype V] [CommRing R] (own:E×Bool→V) (s:ℕ) (k:ℕ)
  (active:Schedule.dim s (Fintype.card E)=k+2)
abbrev nQ:=Schedule.q s (Fintype.card E)
abbrev nB:=baseCopies k (nQ (E:=E) s)
abbrev γ:SourceSeats.Word (k+2) 64:=fun _=>0
abbrev oldL:V→SourceSeats.Word (k+2) 64:=fun _=>γ k
abbrev oldC:E→SourceSeats.Word (k+2) 64:=fun _=>γ k
include active in
theorem capacity:2*Fintype.card E+2≤nB (E:=E) s k:=by
  let h:=Fintype.card E
  have on:2≤Schedule.dim s h:=by rw [active];omega
  obtain ⟨lo,rb⟩:=Schedule.ample s h on
  have eq_:Schedule.b₀ s h=nB (E:=E) s k:=by change OrdinaryMenu.baselineQuarter (Schedule.dim s h) _=_;rw [active]
  rw [eq_] at rb;unfold Schedule.input at lo;omega
include active in
omit [Fintype V] in
theorem fill (u v:SourceSeats.Word (k+2) 64):
    adjust (oldLoad own (oldL (V:=V) k) (oldC (E:=E) k) u v)≤height (k+2) (nB (E:=E) s k):=by
  have raw:oldLoad own (oldL (V:=V) k) (oldC (E:=E) k) u v≤Fintype.card (E×Bool):=
    Fintype.card_subtype_le _
  have bound:=capacity (E:=E) s k active
  have two:0<2^(k+2):=Nat.two_pow_pos _
  have room:nB (E:=E) s k*4≤height (k+2) (nB (E:=E) s k):=Nat.le_mul_of_pos_right _ two
  simp only [Fintype.card_prod,Fintype.card_bool] at raw;unfold adjust;split <;>omega
include active in
theorem edges_fit:Fintype.card E≤(2*nB (E:=E) s k)*4*2^k:=by
  have cap:=capacity (E:=E) s k active
  have le:(2*nB (E:=E) s k)*4≤(2*nB (E:=E) s k)*4*2^k:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  omega
abbrev tiles:=selected (γ k) (edges_fit (E:=E) s k active)
theorem aligned (e:E):cell (seat (tiles s k active e) 0)=(γ k,γ k):=selected_class _ _ _
variable (T:OrdinaryMenu.Tensors own R)
abbrev packed:=samePack own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T
abbrev owners_ (i:Fin (k+2)):=sameGroups own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T i
theorem distinguished {n:ℕ} (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:R)^(k+2+1)=0):
    contraction (SelectedRecurrence.childNet (symbols 0) (show 0<k+2 by omega) (origin (k+2)+1) 0
      (packed own s k active T) (owners_ own s k active T 0) (ZeroMode.empty _ 0 n) (γ k 0))=
      contraction (subdivide own T):=by
  rw [same_child own (oldL k) (oldC k) (fill own s k active) (γ k) (tiles s k active) (aligned s k active) T φ hp,if_pos rfl]
theorem exact_size:
    wires (packed own s k active T).P=3*2^(2*Nat.clog 2 (64*(s+2*Fintype.card E+2))-2):=by
  have actual:=Schedule.physical_mass s (Fintype.card E) (by rw [active];omega)
  change wires (full (k+2) (pages (k+2) 64 (2*baseCopies k (nQ (E:=E) s))))=_
  unfold Schedule.b₀ at actual
  rw [active] at actual
  exact actual
end Paper7.OrdinaryMenuDiagonal
#print axioms Paper7.OrdinaryMenuDiagonal.distinguished
#print axioms Paper7.OrdinaryMenuDiagonal.exact_size
