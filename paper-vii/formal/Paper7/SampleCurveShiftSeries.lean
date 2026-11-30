import Paper7.SampleCurveShiftEndpoint
import Paper7.SampleCurveSemantics

/-! Finite Newton reconstruction at the actual measured words and exact
integer lifting of each active coefficient at one less than the full price. -/

namespace Paper7.SampleCurve

open Finset Polynomial
open FinitePrecision PromisePrecision
open TruncatedProbeMenu (Base reduce)
open scoped BigOperators

def shifted (s p x : ℕ) : Word p := (floorShift s x : Word p)

private theorem residue_word (p:ℕ) (z:ℤ) : (shiftResidue p z:Word p)=(z:Word p) := by
  have hc : (shiftResidue p z : ℤ)=z%(2:ℤ)^p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have h := (ZMod.intCast_eq_intCast_iff (shiftResidue p z:ℤ) z (2^p)).mpr (by
    simp only [Nat.cast_pow,Nat.cast_ofNat,hc]
    exact Int.mod_modEq _ _)
  simpa only [Int.cast_natCast] using h

private theorem series {N x:ℕ} (hx:x<N) (p s:ℕ) :
    ∑i ∈ range N,(x.choose i:Word p)*(shiftResidue p (shiftDiff s i):Word p) = shifted s p x := by
  have sub : range (x+1) ⊆ range N := range_mono hx
  have eqn : ∑i ∈ range N,(x.choose i:ℤ)*shiftDiff s i=floorShift s x := by
    rw [←sum_subset sub (by
      intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hi;omega),Nat.cast_zero,zero_mul])]
    simpa only [shiftDiff,nsmul_eq_mul,mul_one,zero_add,Nat.cast_id] using
      (shift_eq_sum_fwdDiff_iter (1:ℕ) (floorShift s) x 0).symm
  have ec := congrArg (fun z:ℤ => (z:Word p)) eqn
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,shifted,residue_word] using ec

private theorem coefficient (a d r : ℕ) (h:d ≤ a+r.factorization 2) :
    ∃c:Base,c*2^d = 2^a*(r:Base) := by
  let v := r.factorization 2
  let q := ordCompl[2] r
  have he : (2:Base)^v*(q:Base)=(r:Base) := by
    simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n:ℕ=>(n:Base)) (Nat.ordProj_mul_ordCompl_eq_self r 2)
  refine ⟨2^(a+v-d)*(q:Base),?_⟩
  rw [←he,←mul_assoc,mul_right_comm,←pow_add,←pow_add,Nat.sub_add_cancel h]

theorem series_terminal {N p s a:ℕ} {S:Finset ℕ} (hs:S ⊆ range N)
    (enough : ∀i∈range N,shiftResidue p (shiftDiff s i)≠0 →
       price i i (S.card-1) ≤ a+(shiftResidue p (shiftDiff s i)).factorization 2) :
    PromisePrecision.Terminal (raw S) [] p a fun x=>shifted s p x.val := by
  classical
  let r (i:ℕ) := shiftResidue p (shiftDiff s i)
  have entries (i : Fin N) : ∃P : Polynomial Base,∀x∈S,
      P.eval (x:Base)=2^a*((x.choose i.val:Base)*(r i.val:Base)) := by
    by_cases hz:r i.val=0
    · exact ⟨0,fun _ _ => by simp [hz]⟩
    obtain ⟨Q,hQ⟩ := interpolate i.val (S.card-1) S 0 i.val (by omega) (fun _ _=>Nat.zero_le _) le_rfl
    obtain ⟨c,hc⟩ := coefficient a (price i.val i.val (S.card-1)) (r i.val) (enough i.val (mem_range.mpr i.isLt) hz)
    refine ⟨C c*Q,fun x hx => ?_⟩
    rw [eval_mul,eval_C,hQ x hx,Nat.sub_zero,←mul_assoc,hc]
    ring
  choose P hp using entries
  let V (x:ℕ) : Base := ∑i : Fin N,(x.choose i.val:Base)*(r i.val:Base)
  refine (terminal_numerator ..).mpr
    ⟨∑i,P i,fun x=>V x.val,fun x=>?_,fun x=>?_⟩
  · rw [eval_finset_sum,show 2^a*V x.val=∑i:Fin N,2^a*((x.val.choose i.val:Base)*(r i.val:Base)) from Finset.mul_sum ..]
    exact sum_congr rfl fun i _=>hp i x.val x.property
  · simp only [V,map_sum,map_mul,map_natCast]
    exact (Fin.sum_univ_eq_sum_range (fun i=>(x.val.choose i:Word p)*(r i:Word p)) N).trans
      (series (mem_range.mp (hs x.property)) p s)

theorem cheaper {u k N : ℕ} (hk:0<k) {S:Finset ℕ} (hs:S ⊆ range N)
    (small:S.card≤firstOrder u k/2) :
    PromisePrecision.Terminal (raw S) [] k (shiftPrice (u+2) k - 1) fun x=>shifted (u+2) k x.val := by
  apply series_terminal hs
  intro i _ hr
  have h := first_coefficient (n:=i) hk hr
  have hf : price i i (S.card-1) ≤ factOrder i := by
    change _ ≤ i.factorial.factorization 2
    rw [←full (B:=i) (m:=i) (k:=max (S.card-1) (i/2)) le_rfl (le_max_right ..)]
    exact price_mono i i (le_max_left _ _)
  have active := full_positive u k hk
  by_cases lt : i<firstOrder u k
  · have := h.2 lt
    omega
  · by_cases pos : S.Nonempty
    · have cardpos := pos.card_pos
      have strict := below_full (k:=S.card-1) (le_refl i) (by omega)
      change price i i (S.card-1)<factOrder i at strict
      omega
    · have emp := not_nonempty_iff_eq_empty.mp pos
      simp [emp]

#print axioms series_terminal
#print axioms cheaper

end Paper7.SampleCurve
