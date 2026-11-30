import Paper7.FinitePrecisionBoundedTraces
import Paper7.DegreeComponent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots

/-! Multiplicities on an arbitrary finite residue-digit grid, including
the common low-order coefficient chosen by a simultaneous refinement. -/

namespace Paper7.RadixGrid

open scoped BigOperators
open MvPolynomial
open Paper7.DegreeComponent (translate)

variable {K : Type*} [Field K]

private noncomputable abbrev shift {S : Type*} [CommRing S] (s : S) :=
  (Polynomial.algEquivAevalXAddC s).toRingHom

private theorem shift_def {S : Type*} [CommRing S] (s : S) (Q : Polynomial S) :
    shift s Q = Q.comp (Polynomial.X+Polynomial.C s) := rfl


private theorem tower_translate {n : ℕ} (r : Fin n → K) (s : K)
    (P : MvPolynomial (Fin (n+1)) K) :
    finSuccEquiv K n (translate (Fin.cons s r) P) =
      shift (C s) ((finSuccEquiv K n P).map (translate r)) := by
  let e := (finSuccEquiv K n).toRingHom
  let τ := shift (C s : MvPolynomial (Fin n) K)
  have h : e.comp (translate (Fin.cons s r)) = τ.comp ((Polynomial.mapRingHom (translate r)).comp e) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [e,τ,translate,finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e,τ,translate,finSuccEquiv_apply]
      · simp [e,τ,translate,finSuccEquiv_apply]
  exact DFunLike.congr_fun h P

private noncomputable def scalarCoeff {n : ℕ} (α : Fin n →₀ ℕ)
    (P : Polynomial (MvPolynomial (Fin n) K)) : Polynomial K :=
  Polynomial.ofFinsupp (P.toFinsupp.mapRange (coeff α) (coeff_zero α))

private theorem scalarCoeff_coeff {n : ℕ} (α : Fin n→₀ℕ)
    (P : Polynomial (MvPolynomial (Fin n) K)) (j : ℕ) :
    (scalarCoeff α P).coeff j = coeff α (P.coeff j) := rfl

private theorem scalarCoeff_add {n : ℕ} (α : Fin n→₀ℕ)
    (P Q : Polynomial (MvPolynomial (Fin n) K)) :
    scalarCoeff α (P+Q)=scalarCoeff α P+scalarCoeff α Q := by
  ext j
  simp [scalarCoeff_coeff]

private theorem scalar_taylor {n : ℕ} (α : Fin n→₀ℕ)
    (P : Polynomial (MvPolynomial (Fin n) K)) (s : K) :
    scalarCoeff α (shift (C s) P) = shift s (scalarCoeff α P) := by
  classical
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add,scalarCoeff_add,hP,hQ]
  | monomial k A =>
    have hm : scalarCoeff α (Polynomial.monomial k A) = Polynomial.monomial k (coeff α A) := by
      ext j
      simp only [scalarCoeff_coeff,Polynomial.coeff_monomial]
      split_ifs <;> simp
    rw [hm,shift_def,shift_def,Polynomial.monomial_comp,Polynomial.monomial_comp]
    ext j
    simp only [scalarCoeff_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_add_C_pow]
    rw [← map_pow,← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin n) K),← map_mul,mul_comm A,coeff_C_mul]
    ring

private theorem root_sum_bound (q : ℕ) (digit : Fin q → K) (hd : Function.Injective digit)
    (Q : Polynomial K) :
    (∑ t, Q.rootMultiplicity (digit t)) ≤ Q.natDegree := by
  classical
  have hsub : ∀ (M : Multiset K), (∑ t, M.count (digit t)) ≤ M.card := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      simp only [Multiset.count_cons,Finset.sum_add_distrib,Multiset.card_cons]
      have h : (∑ t : Fin q, if digit t=a then 1 else 0) ≤ 1 := by
        by_cases he : ∃t, digit t=a
        · obtain ⟨u,rfl⟩ := he
          simp [hd.eq_iff]
        · simp [fun t => not_exists.mp he t]
      omega
  simpa only [Polynomial.count_roots] using (hsub Q.roots).trans Q.card_roots'

private theorem taylor_at_multiplicity (s : K) (Q : Polynomial K) (hQ : Q≠0) :
    (shift s Q).coeff (Q.rootMultiplicity s) ≠ 0 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree]
  change (shift s Q).coeff (shift s Q).natTrailingDegree ≠ 0
  exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (Polynomial.comp_X_add_C_ne_zero_iff.mpr hQ)

private theorem peel {n : ℕ} (P : MvPolynomial (Fin (n+1)) K)
    (r : Fin n → K) (α : Fin n→₀ℕ)
    (hα : coeff α (translate r (finSuccEquiv K n P).leadingCoeff) ≠ 0) :
    ∃ Q : Polynomial K, Q ≠ 0 ∧ Q.natDegree=(finSuccEquiv K n P).natDegree ∧
      ∀s, coeff (α.cons (Q.rootMultiplicity s)) (translate (Fin.cons s r) P) ≠ 0 := by
  let T := finSuccEquiv K n P
  let Q := scalarCoeff α (T.map (translate r))
  have hc (j) : Q.coeff j = coeff α (translate r (T.coeff j)) := by
    simp [Q,scalarCoeff_coeff]
  have htop : Q.coeff T.natDegree ≠ 0 := by rw [hc,Polynomial.coeff_natDegree]; exact hα
  have hQ : Q ≠ 0 := fun he => htop (by rw [he,Polynomial.coeff_zero])
  have hdeg : Q.natDegree = T.natDegree := by
    apply le_antisymm _ (Polynomial.le_natDegree_of_ne_zero htop)
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [hc,Polynomial.coeff_eq_zero_of_natDegree_lt hj,map_zero,coeff_zero]
  refine ⟨Q,hQ,hdeg,fun s => ?_⟩
  rw [← finSuccEquiv_coeff_coeff, tower_translate,← scalarCoeff_coeff,scalar_taylor]
  exact taylor_at_multiplicity s Q hQ

section Translate

variable {I R S : Type*} [CommRing R] [CommRing S]

theorem map_translate (f : R→+*S) (r : I→R) (P : MvPolynomial I R) :
    MvPolynomial.map f (translate r P) = translate (fun i => f (r i)) (MvPolynomial.map f P) := by
  have hh : (MvPolynomial.map f).comp (translate r) =
      (translate (fun i => f (r i))).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [translate]
  exact DFunLike.congr_fun hh P

theorem eval_translate (r x : I→R) (P : MvPolynomial I R) :
    eval x (translate r P) = eval (fun i => x i+r i) P := by
  have hh : (eval x).comp (translate r) = eval (fun i => x i+r i) := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [translate]
  exact DFunLike.congr_fun hh P

theorem translate_ne_zero (r : I→R) {P : MvPolynomial I R} (hP : P≠0) : translate r P≠0 := by
  have hh : (translate (fun i => -r i)).comp (translate r) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [translate]
  intro hz
  have h := DFunLike.congr_fun hh P
  rw [RingHom.comp_apply,hz,map_zero,RingHom.id_apply] at h
  exact hP h.symm

theorem translate_degree [Nontrivial R] [Fintype I] (r : I→R) (P : MvPolynomial I R) :
    (translate r P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro α hα
  rw [translate,eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply (totalDegree_finset_prod _ _).trans
  apply le_trans _ (order_le_degree hα)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have hh : ((X i+C (r i) : MvPolynomial I R)).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (by simp)
  simpa using Nat.mul_le_mul_left (α i) hh

end Translate

noncomputable def localOrder {I : Type*} [Fintype I] (r : I→K) (P : MvPolynomial I K) : ℕ := by
  classical
  exact if h : ∃k, ∃α, order α=k ∧ coeff α (translate r P)≠0 then Nat.find h else 0

theorem localOrder_le {I : Type*} [Fintype I] (r : I→K) (P : MvPolynomial I K)
    {α : I→₀ℕ} (hα : coeff α (translate r P)≠0) : localOrder r P ≤ order α := by
  classical
  have hh : ∃k, ∃α, order α=k ∧ coeff α (translate r P)≠0 := ⟨_,α,rfl,hα⟩
  rw [localOrder,dif_pos hh]
  exact Nat.find_min' hh ⟨α,rfl,hα⟩

theorem localOrder_witness {I : Type*} [Fintype I] (r : I→K) (P : MvPolynomial I K) (hP : P≠0) :
    ∃α, order α=localOrder r P ∧ coeff α (translate r P)≠0 := by
  classical
  have hh : ∃k, ∃α, order α=k ∧ coeff α (translate r P)≠0 := by
    by_contra! hn
    exact translate_ne_zero r hP (MvPolynomial.ext _ _ (fun α => by simpa using hn (order α) α rfl))
  rw [localOrder,dif_pos hh]
  exact Nat.find_spec hh

theorem localOrder_le_degree {I : Type*} [Fintype I] (r : I→K) (P : MvPolynomial I K) (hP : P≠0) :
    localOrder r P ≤ P.totalDegree := by
  obtain ⟨α,he,hα⟩ := localOrder_witness r P hP
  rw [← he]
  exact (order_le_degree (MvPolynomial.mem_support_iff.mpr hα)).trans (translate_degree r P)

omit [Field K] in
private theorem digit_cons {n q : ℕ} (digit : Fin q→K)
    (x : Fin q) (r : Fin n→Fin q) :
    (fun i : Fin (n+1) => digit (Fin.cons (α := fun _ => Fin q) x r i)) = Fin.cons (α := fun _ => K) (digit x) (fun i => digit (r i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem order_cons {n : ℕ} (α : Fin n→₀ℕ) (k : ℕ) : order (α.cons k)=k+order α := by
  simp only [order,Fin.sum_univ_succ,Finsupp.cons_zero,Finsupp.cons_succ]

/-- Full multiplicity Schwartz--Zippel, with the constant grid dimension
zero included by using q times the sum and q^n on the right. -/
theorem digit_multiplicity_sum (q : ℕ) (digit : Fin q→K) (hd : Function.Injective digit) :
    ∀ {n} (P : MvPolynomial (Fin n) K), P≠0 →
      q*(∑ r : Fin n→Fin q,localOrder (fun i => digit (r i)) P) ≤ q^n*P.totalDegree
  | 0,P,hP => by
    have h (r : Fin 0→Fin q) : localOrder (fun i => digit (r i)) P = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (localOrder_le_degree _ P hP).trans
      rw [P.eq_C_of_isEmpty,totalDegree_C]
    simp [h]
  | n+1,P,hP => by
    classical
    let T := finSuccEquiv K n P
    let L := T.leadingCoeff
    let k := T.natDegree
    have hT : T≠0 := EmbeddingLike.map_ne_zero_iff.mpr hP
    have hL : L≠0 := Polynomial.leadingCoeff_ne_zero.mpr hT
    have hdeg : L.totalDegree+k≤P.totalDegree := by
      apply MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le
      exact hL
    let m (r : Fin n→Fin q) := localOrder (fun i => digit (r i)) L
    let M (x : Fin (n+1)→Fin q) := localOrder (fun i => digit (x i)) P
    have hslice (r : Fin n→Fin q) : (∑s, M (Fin.cons s r)) ≤ k+q*m r := by
      obtain ⟨α,hm,hα⟩ := localOrder_witness (fun i => digit (r i)) L hL
      obtain ⟨Q,_,hk,hQ⟩ := peel P _ α hα
      calc
        _ ≤ ∑s, (Q.rootMultiplicity (digit s)+m r) := by
          apply Finset.sum_le_sum
          intro s _
          dsimp only [M]
          rw [digit_cons]
          simpa only [order_cons,hm,m] using localOrder_le _ P (hQ (digit s))
        _ ≤ _ := by
          rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
          exact Nat.add_le_add_right ((root_sum_bound q digit hd Q).trans hk.le) _
    have hsplit : (∑ x,M x) = ∑r : Fin n→Fin q,∑s, M (Fin.cons s r) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin q)).sum_comp M,Fintype.sum_prod_type,Finset.sum_comm]
      rfl
    have hsum : (∑ x,M x) ≤ q^n*k+q*(∑ r,m r) := by
      rw [hsplit]
      exact (Finset.sum_le_sum (fun r _ => hslice r)).trans_eq (by
        simp [Finset.sum_add_distrib,← Finset.mul_sum ])
    have hind := digit_multiplicity_sum q digit hd L hL
    change q*(∑ r,m r) ≤ q^n*L.totalDegree at hind
    change q*(∑ x,M x) ≤ _
    calc
      _ ≤ q*(q^n*k+q^n*L.totalDegree) :=
        Nat.mul_le_mul_left _ (hsum.trans (Nat.add_le_add_left hind _))
      _ = q^(n+1)*(L.totalDegree+k) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hdeg

/-- One actual digit vector simultaneously keeps the sum of all local
orders within the previous total-degree budget divided by q. -/
theorem common_digit {n q : ℕ} (hq : 0<q) (digit : Fin q→K) (hd : Function.Injective digit)
    {T : Type*} [Fintype T] (Q : T→MvPolynomial (Fin n) K) (hQ : ∀t,Q t ≠ 0) :
    ∃r : Fin n→Fin q, q*(∑t,localOrder (fun i => digit (r i)) (Q t)) ≤ ∑t,(Q t).totalDegree := by
  classical
  let m (r : Fin n→Fin q) := ∑t,localOrder (fun i => digit (r i)) (Q t)
  have hav : q*(∑ r,m r) ≤ q^n*(∑t,(Q t).totalDegree) := by
    dsimp only [m]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun t _ => digit_multiplicity_sum q digit hd _ (hQ t))
  let r0 : Fin n → Fin q := fun _ => ⟨0,hq⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_min_image Finset.univ m ⟨r0,Finset.mem_univ _⟩
  refine ⟨r,?_⟩
  change q*(m r) ≤ _
  have hl := Finset.sum_le_sum (fun s (hs : s∈Finset.univ) => hr s hs)
  have hmin : q^n*m r ≤ (∑ s,m s) := by simpa using hl
  apply Nat.le_of_mul_le_mul_left (c := q^n) _ (Nat.pow_pos hq)
  calc
    q^n*(q*m r) = q*(q^n*m r) := by ring
    _ ≤ q*(∑s,m s) := Nat.mul_le_mul_left _ hmin
    _ ≤ _ := hav

#print axioms common_digit
#print axioms digit_multiplicity_sum

end Paper7.RadixGrid
