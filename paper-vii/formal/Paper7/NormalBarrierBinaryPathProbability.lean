import Paper7.NormalBarrierBinaryPathSource

/-! Count the complete fair bit tapes of the binary machine, including
zero field coordinates and the zero functional. The extension hypotheses
refer to the original Boolean predicates and their private assignments. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open Fingerprint StatePath LiteralBasis
open scoped BigOperators Classical

variable {E S:Type} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}
def goodFields (H:OwnedLocals.Model E S w):Finset (Fin w→K w):=
  Finset.univ.filter (fun z=>OwnedLocals.contract H z≠0)
theorem fields (H:OwnedLocals.Model E S w) (W:Finset (Finset (Fin w))) (yes:W.Nonempty)
    (odd:∀A∈W,Odd (OwnedLocals.extensions H A).card) (reject:∀A∉W,(OwnedLocals.extensions H A).card=0):
    (Fintype.card (K w))^w≤2*(goodFields H).card:=by
  let U:Finset (K w):=Finset.univ
  have c:=OwnedLocals.failure_rate H W yes odd reject U
  have pos:0<(U.card:ℚ≥0):=by exact_mod_cast Fintype.card_pos
  have space:2*w≤U.card:=by rw [Finset.card_univ,field_card];exact (Nat.le_succ _).trans (room_for_weights w)
  have rate:(w:ℚ≥0)/U.card≤1/2:=by
    rw [div_le_div_iff₀ pos (by norm_num)]
    simpa [mul_comm] using (show (2:ℚ≥0)*w≤U.card by exact_mod_cast space)
  have r:=(div_le_div_iff₀ (pow_pos pos w) (by norm_num:(0:ℚ≥0)<2)).mp (c.trans rate)
  have bound:2*(OwnedLocals.bad H U).card≤U.card^w:=by
    exact_mod_cast (by simpa [mul_comm] using r : (2:ℚ≥0)*(OwnedLocals.bad H U).card≤(U.card:ℚ≥0)^w)
  have split:=Finset.filter_card_add_filter_neg_card_eq_card (s:=(Finset.univ:Finset (Fin w→K w)))
    (fun z=>OwnedLocals.contract H z=0)
  have failed:OwnedLocals.bad H U=Finset.univ.filter (fun z:Fin w→K w=>OwnedLocals.contract H z=0):=by
    simp [OwnedLocals.bad,U]
  rw [←failed] at split
  change (OwnedLocals.bad H U).card+(goodFields H).card=(Finset.univ:Finset (Fin w→K w)).card at split
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] at split
  change 2*(OwnedLocals.bad H U).card≤(Fintype.card (K w))^w at bound
  omega

def seedHits (H:OwnedLocals.Model E S w):Finset (Seed w):=Finset.univ.filter
  (fun p=>dual (B w) p.2 (OwnedLocals.contract H p.1)≠0)
theorem seed_tally (H:OwnedLocals.Model E S w):2*(seedHits H).card=2^degree w*(goodFields H).card:=by
  have eq:(seedHits H).card=∑z:Fin w→K w,(detected (B w) (OwnedLocals.contract H z)).card:=by
    unfold seedHits
    rw [Finset.card_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro z _;exact (Finset.card_filter _ _).symm
  rw [eq,Finset.mul_sum]
  calc
    _ = ∑z:Fin w→K w,if OwnedLocals.contract H z≠0 then 2^degree w else 0:=by
      apply Finset.sum_congr rfl;intro z _
      by_cases h:OwnedLocals.contract H z≠0
      · simpa [h] using half_duals (B w) h
      · simp [not_ne_iff.mp h,detected]
    _ = _:=by rw [←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,mul_comm];rfl

def realTrial {H:OwnedLocals.Model E S w} (q:Outlet H) (coins:Coins w):Bit:=
  NativeNetwork.contraction (subdivided (graph q.host (fair w coins)))
def winning {H:OwnedLocals.Model E S w} (q:Outlet H):Finset (Coins w):=Finset.univ.filter (fun z=>realTrial q z≠0)
def losing {H:OwnedLocals.Model E S w} (q:Outlet H):Finset (Coins w):=Finset.univ.filter (fun z=>realTrial q z=0)
theorem actual_tapes {H:OwnedLocals.Model E S w} (q:Outlet H) (separate:Function.Injective q.wire):
    (winning q).card=(seedHits H).card:=by
  apply Finset.card_bij (fun x _=>fair w x)
  · intro x hx;simpa [winning,seedHits,realTrial,original_subdivision q separate] using hx
  · intro x _ y _ eq;exact (fair w).injective eq
  · intro z hz
    refine ⟨(fair w).symm z,?_,(fair w).apply_symm_apply z⟩
    simpa [winning,seedHits,realTrial,original_subdivision q separate] using hz
theorem sound {H:OwnedLocals.Model E S w} (q:Outlet H) (separate:Function.Injective q.wire)
    (empty:∀A,(OwnedLocals.extensions H A).card=0) (x:Coins w):realTrial q x=0:=by
  rw [realTrial,original_subdivision q separate,OwnedLocals.no_false_hit H empty,map_zero]
def funHits {w:ℕ} (x:Coins w→Bit):Finset (Coins w):=Finset.univ.filter (fun c=>x c≠0)
def funMiss {w:ℕ} (x:Coins w→Bit):Finset (Coins w):=Finset.univ.filter (fun c=>x c=0)
theorem function_rates (H:OwnedLocals.Model E S w) (x:Coins w→Bit)
    (truth:∀z,x z=dual (B w) (fair w z).2 (OwnedLocals.contract H (fair w z).1))
    (W:Finset (Finset (Fin w))) (yes:W.Nonempty) (odd:∀A∈W,Odd (OwnedLocals.extensions H A).card)
    (reject:∀A∉W,(OwnedLocals.extensions H A).card=0):
    Fintype.card (Coins w)≤4*(funHits x).card ∧
    64*(Fintype.piFinset (fun _:Fin 3=>funMiss x)).card≤27*Fintype.card (Fin 3→Coins w) ∧
    2*(Fintype.piFinset (fun _:Fin 3=>funMiss x)).card<Fintype.card (Fin 3→Coins w):=by
  have same:(funHits x).card=(seedHits H).card:=by
    apply Finset.card_bij (fun z _=>fair w z)
    · intro z hz;simpa [funHits,seedHits,truth] using hz
    · intro z _ v _ h;exact (fair w).injective h
    · intro z hz;refine ⟨(fair w).symm z,?_,(fair w).apply_symm_apply z⟩
      simpa [funHits,seedHits,truth] using hz
  have one:Fintype.card (Coins w)≤4*(funHits x).card:=by
    rw [Fintype.card_congr (fair w),same]
    change Fintype.card ((Fin w→K w)×(Fin (degree w)→Bit))≤_
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    calc
      _ ≤ (2*(goodFields H).card)*2^degree w:=Nat.mul_le_mul_right _ (fields H W yes odd reject)
      _ = 2*(2^degree w*(goodFields H).card):=by ring
      _ = _:=by rw [←seed_tally H];ring
  have balance:(funMiss x).card+(funHits x).card=Fintype.card (Coins w):=by
    simpa [funMiss,funHits] using Finset.filter_card_add_filter_neg_card_eq_card
      (s:=(Finset.univ:Finset (Coins w))) (fun c=>x c=0)
  have oneLoss:4*(funMiss x).card≤3*Fintype.card (Coins w):=by omega
  have cube:=Nat.pow_le_pow_left oneLoss 3
  refine ⟨one,?_,three_trials (funMiss x) (funHits x) balance one⟩
  simpa only [mul_pow,Fintype.card_piFinset_const,Finset.card_univ,Fintype.card_fin,Fintype.card_fun,
    show 4^3=64 by decide,show 3^3=27 by decide] using cube
theorem rates {H:OwnedLocals.Model E S w} (q:Outlet H) (separate:Function.Injective q.wire)
    (W:Finset (Finset (Fin w))) (yes:W.Nonempty) (odd:∀A∈W,Odd (OwnedLocals.extensions H A).card)
    (reject:∀A∉W,(OwnedLocals.extensions H A).card=0):
    Fintype.card (Coins w)≤4*(winning q).card ∧
    64*(Fintype.piFinset (fun _:Fin 3=>losing q)).card≤27*Fintype.card (Fin 3→Coins w) ∧
    2*(Fintype.piFinset (fun _:Fin 3=>losing q)).card<Fintype.card (Fin 3→Coins w):=by
  exact function_rates H (realTrial q) (fun z=>original_subdivision q separate (fair w z)) W yes odd reject

end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.sound
#print axioms Paper7.NormalBarrier.BinaryPath.rates
