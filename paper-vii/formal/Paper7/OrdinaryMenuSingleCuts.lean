import Paper7.OrdinaryMenuPaddedPopulation
import Paper7.AlgebraWordFactors
import Paper7.MainLayoutParameters

/-! A separate common split for all coordinates of either genuine
printed route. Its live signs are literal positive permissions and
all the other positive and added unit signs are fixed. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore
open HeavyWords SourceUnions TwoPrinted PhysicalCells HCPermissions OrdinaryPermissions Filter
open scoped Topology Classical BigOperators

theorem growing_room (C:ℕ):∀ᶠ N:ℕ in atTop,∀S,0<S→S^16≤C*N^4→128*S≤N ∧ N.sqrt/128≤N/(128*S):=by
  filter_upwards [eventually_ge_atTop (max C (128^2))] with N enough S pos power_
  have big:128^2≤N:=(Nat.le_max_right ..).trans enough
  have pay:C≤N^4:=((Nat.le_max_left ..).trans enough).trans (Nat.le_self_pow (by decide) _)
  have square:S^2≤N:=by
    by_contra! h
    have high:=Nat.pow_lt_pow_left h (by decide:8≠0)
    have pay':C*N^4≤N^8:=by calc
      _≤N^4*N^4:=Nat.mul_le_mul_right _ pay
      _=_:=by ring
    rw [←pow_mul] at high;exact (not_lt_of_ge (power_.trans pay')) high
  have root_:S≤N.sqrt:=Nat.le_sqrt.mpr (by simpa only [pow_two] using square)
  have base:128≤N.sqrt:=Nat.le_sqrt.mpr (by simpa only [pow_two] using big)
  have sqroot:N.sqrt*N.sqrt≤N:=by simpa only [pow_two] using Nat.sqrt_le' N
  have up:128*S≤N:=(Nat.mul_le_mul base root_).trans sqroot
  refine ⟨up,?_⟩
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) pos)).mpr
  calc _=((N.sqrt/128)*128)*S:=by ring
       _≤N.sqrt*N.sqrt:=Nat.mul_le_mul (Nat.div_mul_le_self ..) root_
       _≤N:=sqroot

theorem main_alphabet (B:ℕ):∀ᶠ L:ℕ in atTop,B≤MainLayout.groups L (Nat.clog 2 L):=by
  filter_upwards [MainSparse.clog_power_eventually (B*B) 4,Filter.eventually_ge_atTop 2] with L cost large
  have p:0<(Nat.clog 2 L)^4:=pow_pos (Nat.clog_pos (by decide) large) _
  apply Nat.le_sqrt.mpr
  exact (Nat.le_div_iff_mul_le p).mpr cost

variable {N K u:ℕ} {A:Type} [Fintype A] [AddCommGroup A] [DecidableEq A]
  [Nonempty (Fin K)] (root:Fin N) (owner:CopyCuts.Port N K→Word u A)
theorem single (C:ℕ) (load:∀w,Fintype.card A^(u+1)*size owner w≤C*Fintype.card (CopyCuts.Port N K))
    (orbit:4*C<3*Fintype.card A) (capacity:128*Fintype.card A^(u+1)≤N):
    ∃z:WordRestriction.Source N (N/(128*Fintype.card A^(u+1))) K u A,
      (∀p,owner (WordRestriction.pin z p)=z.words p.2) ∧
      ∀sign,CopyCuts.countCNF root (WordRestriction.assignment z sign)=∏i,((sign i false).toNat+(sign i true).toNat):=by
  obtain ⟨z,h⟩:=WordRestriction.common owner C load orbit capacity
  have pos:0<Fintype.card A^(u+1):=pow_pos Fintype.card_pos _
  exact ⟨z,h,WordRestriction.count z root (by omega)⟩

theorem printed_words (r Q L n:ℕ)(_pos:0<r)(n2:1<n)(groups:(r*r)^Q≤2^(L/128))(log_:L=Nat.clog 2 n):
    (r^Q)^256≤2*n:=by
  have power:=Nat.pow_le_pow_left groups 128
  have leftEq:((r*r)^Q)^128=(r^Q)^256:=by
    rw [mul_pow,←pow_two,←pow_mul]
  have e:(L/128)*128≤L:=Nat.div_mul_le_self .. 
  have upper:=Nat.pow_pred_clog_lt_self (by decide:1<2) n2
  have lg:0<L:=log_ ▸ Nat.clog_pos (by decide) n2
  have eq:2^L=2^(L-1)*2:=by rw [←pow_succ,show L-1+1=L by omega]
  rw [←log_] at upper
  have upper':(2:ℕ)^(L-1)<n:=by simpa only [Nat.pred_eq_sub_one] using upper
  have bound:(2:ℕ)^L≤2*n:=by
    rw [eq]
    exact (Nat.mul_le_mul_right 2 upper'.le).trans_eq (Nat.mul_comm n 2)
  calc (r^Q)^256≤(2^(L/128))^128:=by simpa only [leftEq] using power
       _=2^((L/128)*128):=(pow_mul 2 (L/128) 128).symm
       _≤2^L:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) e
       _≤2*n:=bound

end Paper7.OrdinaryMenuCore
#print axioms Paper7.OrdinaryMenuCore.growing_room
#print axioms Paper7.OrdinaryMenuCore.single
