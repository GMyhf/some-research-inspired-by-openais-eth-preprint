import Paper7.FinitePrecisionMultiplicity

/-! A genuine common prefix for a finite list of primitive polynomials,
and the arbitrary-prefix bounded-trace extraction theorem. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open MvPolynomial
open Paper7.DegreeComponent (translate)

variable {R T : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [Fintype T] {n : ℕ}

private noncomputable abbrev red (P : MvPolynomial (Fin n) R) := MvPolynomial.map (IsLocalRing.residue R) P

private theorem refine_one {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (hgen : ∀z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (d D : ℕ) (Q : T→MvPolynomial (Fin n) R) (hp : ∀t,red (Q t)≠0)
    (hd : ∀t,(red (Q t)).totalDegree ≤ d) (hs : (∑t,(red (Q t)).totalDegree)≤D) :
    ∃ r : Fin n→Fin q, ∃ a : T→ℕ, ∃ P : T→MvPolynomial (Fin n) R,
      (∀t,a t≤d) ∧ (∀t,red (P t)≠0) ∧ (∀t,(red (P t)).totalDegree≤d) ∧
      (∑t,(red (P t)).totalDegree)≤D/q ∧
      ∀ t (x : Fin n→R), eval (fun i => digit (r i)+π*x i) (Q t)=π^(a t)*eval x (P t) := by
  classical
  let res := IsLocalRing.residue R
  obtain ⟨r,hr⟩ := common_digit (by omega : 0<q) (fun r => res (digit r)) hsep (fun t => red (Q t)) hp
  let c (i : Fin n) := digit (r i)
  let m (t : T) := localOrder (fun i => res (c i)) (red (Q t))
  have hm (t : T) : m t ≤ d := (localOrder_le_degree _ _ (hp t)).trans (hd t)
  have hbad (t : T) : ∃α, order α ≤ m t ∧ res (coeff α (translate c (Q t)))≠0 := by
    obtain ⟨α,hα,hn⟩ := localOrder_witness (fun i => res (c i)) (red (Q t)) (hp t)
    refine ⟨α,hα.le,?_⟩
    rw [← MvPolynomial.coeff_map,map_translate]
    exact hn
  choose a ha P hP hprim hdeg using (fun t =>
    normalize_low_error π hπ0 hπ hgen 1 (m t) zero_lt_one (translate c (Q t)) (hbad t))
  have ham (t : T) : a t ≤ m t := by simpa only [one_mul] using ha t
  refine ⟨r,a,P,fun t => (ham t).trans (hm t),hprim,fun t => (hdeg t).trans (hm t),?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left q (Finset.sum_le_sum (fun t _ => hdeg t))).trans (hr.trans hs)
  · intro t x
    have e := congrArg (eval x) (hP t)
    simp only [pow_one,eval_scalePoly,eval_translate,map_mul,eval_C] at e
    simpa only [c,add_comm] using e

omit [Fintype T] [IsDomain R] [IsLocalRing R] in
private theorem node_cons {q : ℕ} (hq : 1<q) (π : R) (digit : Fin q→R)
    (h0 : digit (digitIndex q hq 0)=0) (t : Fin q) (v : ℕ) :
    node q hq π digit (t.val+q*v) = digit t+π*node q hq π digit v := by
  rw [node_unfold _ _ _ _ h0,show digitIndex q hq (t.val+q*v)=t by
    apply Fin.ext; simp [digitIndex,Nat.mod_eq_of_lt t.isLt]]
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt t.isLt,zero_add]

/-- The chosen prefix and residual primitive factors are outputs of the
proof. There is no assumed cell, multiplicity bound, or final test point. -/
theorem refine_prefix {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (hgen : ∀z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (K d D : ℕ) (Q : T→MvPolynomial (Fin n) R) (hp : ∀t,red (Q t)≠0)
    (hd : ∀t,(red (Q t)).totalDegree≤d) (hs : (∑t,(red (Q t)).totalDegree)≤D) :
    ∃ u : Fin n→ℕ, (∀i,u i<q^K) ∧ ∃ a : T→ℕ, ∃ P : T→MvPolynomial (Fin n) R,
      (∀t,a t≤K*d) ∧ (∀t,red (P t)≠0) ∧ (∑t,(red (P t)).totalDegree)≤D/q^K ∧
      ∀ t (x : Fin n→R), eval (fun i => node q hq π digit (u i)+π^K*x i) (Q t)=π^(a t)*eval x (P t) := by
  classical
  induction K generalizing D Q with
  | zero =>
    refine ⟨fun _ => 0,fun _ => by simp,fun _ => 0,Q,fun _ => by simp,hp,by simpa using hs,?_⟩
    intro t x
    simp [node]
  | succ K ih =>
    obtain ⟨r,a,S,ha,hS,hD,hSum,hval⟩ := refine_one hq π hπ0 hπ hgen digit hsep d D Q hp hd hs
    obtain ⟨v,hv,l,P,hl,hP,hsP,hE⟩ := ih (D/q) S hS hD hSum
    refine ⟨fun i => (r i).val+q*v i,?_,fun t => a t+l t,P,?_,hP,?_,?_⟩
    · intro i
      have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (hv i))
      have h' := (r i).isLt
      rw [Nat.mul_succ] at h
      change (r i).val+q*v i<q^(K+1)
      rw [pow_succ']
      omega
    · intro t
      rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ha t) (hl t)
    · simpa only [Nat.div_div_eq_div_mul,← pow_succ'] using hsP
    · intro t x
      have he := hval t (fun i => node q hq π digit (v i)+π^K*x i)
      rw [hE t x] at he
      simp only [node_cons hq π digit h0,pow_succ',pow_add]
      rw [← mul_assoc] at he
      convert he using 2
      apply congrArg eval
      funext i
      ring

/-- The existence assertion before selecting a witness for the trace index. -/
theorem bounded_trace_jet {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (hgen : ∀z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (b d K p : ℕ) (hb : 0<b)
    (hp : b*d+K*d+factorialLoss q (Fintype.card T*d/q^K)+1≤p)
    (E : T→MvPolynomial (Fin n) R) (selector : (Fin n→ℕ)→(Fin n→ℕ)→T)
    (works : ∀u v, (∀i,u i<q^K) → (∑i,v i)≤Fintype.card T*d/q^K →
      π^p ∣ eval (fun i => π^b*(node q hq π digit (u i)+π^K*node q hq π digit (v i))) (E (selector u v))) :
    ∃t, ∀α, order α≤d → IsLocalRing.residue R (coeff α (E t))=0 := by
  classical
  by_contra! hbad
  choose a ha Q hQ hprim hdeg using (fun t =>
    normalize_low_error π hπ0 hπ hgen b d hb (E t) (hbad t))
  let D := Fintype.card T*d
  have hsum : (∑t,(red (Q t)).totalDegree) ≤ D := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D] using
      Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hdeg t)
  obtain ⟨u,hu,l,P,hl,hP,hsP,he⟩ := refine_prefix hq π hπ0 hπ hgen digit h0 hsep K d D Q hprim hdeg hsum
  obtain ⟨v,hv,hn⟩ := simultaneous_primitive_sample q hq π hπ0 hπ digit h0 hsep P hP (D/q^K) hsP
  let t := selector u v
  have hw := works u v hu hv
  have hqeval := congrArg (eval (fun i => node q hq π digit (u i)+π^K*node q hq π digit (v i))) (hQ t)
  simp only [eval_scalePoly,map_mul,eval_C] at hqeval
  change π^p ∣ eval _ (E t) at hw
  rw [hqeval,he t (fun i => node q hq π digit (v i)),← mul_assoc,← pow_add] at hw
  have ht : a t+l t+(factorialLoss q (D/q^K)+1)≤p := by
    have h1 := ha t
    have h2 := hl t
    dsimp [D]; omega
  have hh := (pow_dvd_pow π ht).trans hw
  rw [pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ hπ0)] at hh
  exact hn t hh

/-- Arbitrary K. Both the input selecting a successful trace and agreement
of all its residue coefficients through degree d are conclusions. -/
theorem bounded_trace_prefix {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (hgen : ∀z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (b d K p : ℕ) (hb : 0<b)
    (hp : b*d+K*d+factorialLoss q (Fintype.card T*d/q^K)+1≤p)
    (E : T→MvPolynomial (Fin n) R) (selector : (Fin n→ℕ)→(Fin n→ℕ)→T)
    (realized : ∀t, ∃u v, (∀i,u i<q^K) ∧ (∑i,v i)≤Fintype.card T*d/q^K ∧ selector u v=t)
    (works : ∀u v, (∀i,u i<q^K) → (∑i,v i)≤Fintype.card T*d/q^K →
      π^p ∣ eval (fun i => π^b*(node q hq π digit (u i)+π^K*node q hq π digit (v i))) (E (selector u v))) :
    ∃t u v, (∀i,u i<q^K) ∧ (∑i,v i)≤Fintype.card T*d/q^K ∧ selector u v=t ∧
      ∀α, order α≤d → IsLocalRing.residue R (coeff α (E t))=0 := by
  obtain ⟨t,ht⟩ := bounded_trace_jet hq π hπ0 hπ hgen digit h0 hsep b d K p hb hp E selector works
  obtain ⟨u,v,hu,hv,e⟩ := realized t
  exact ⟨t,u,v,hu,hv,e,ht⟩

/-- Full scaled-ball correctness allows k=ceil(log_q J). The realizing
input may lie anywhere on that ball. -/
theorem bounded_trace_full_ball {q : ℕ} (hq : 1<q) (π : R) (hπ0 : π≠0)
    (hπ : IsLocalRing.residue R π=0) (hgen : ∀z, IsLocalRing.residue R z=0 → π∣z)
    (digit : Fin q→R) (h0 : digit (digitIndex q hq 0)=0)
    (hsep : Function.Injective (fun r => IsLocalRing.residue R (digit r)))
    (b d p : ℕ) (hb : 0<b)
    (hp : (b+Nat.clog q (Fintype.card T))*d+factorialLoss q d+1≤p)
    (E : T→MvPolynomial (Fin n) R) (selector : (Fin n→R)→T)
    (realized : Function.Surjective selector)
    (works : ∀z,π^p∣eval (fun i => π^b*z i) (E (selector z))) :
    ∃t z, selector z=t ∧ ∀α, order α≤d → IsLocalRing.residue R (coeff α (E t))=0 := by
  let K := Nat.clog q (Fintype.card T)
  have H := Nat.le_pow_clog hq (Fintype.card T)
  have hD : Fintype.card T*d/q^K≤d := Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right d H)
  have hL := factorialLoss_mono q hq hD
  have hprec : b*d+K*d+factorialLoss q (Fintype.card T*d/q^K)+1≤p := by
    have hp' : (b+K)*d+factorialLoss q d+1≤p := hp
    rw [Nat.add_mul] at hp'
    omega
  let x (u v : Fin n→ℕ) (i : Fin n) := node q hq π digit (u i)+π^K*node q hq π digit (v i)
  obtain ⟨t,ht⟩ := bounded_trace_jet hq π hπ0 hπ hgen digit h0 hsep b d K p hb hprec E
    (fun u v => selector (x u v)) (fun u v _ _ => works (x u v))
  obtain ⟨z,hz⟩ := realized t
  exact ⟨t,z,hz,ht⟩

#print axioms bounded_trace_full_ball
#print axioms refine_prefix
#print axioms bounded_trace_prefix

end Paper7.RadixGrid
