import Paper7.AlgebraSignalProducts

/-! A finite deterministic distributed DAG, including arbitrary local
computation, shared registers, arbitrary alphabets, and overlapping tests.
Its mask table is one explicit sitewise linear image of a tensor product
of copies, one copy for each distinct signal. -/

namespace Paper7.SignalPrice

noncomputable section

open Finset MaskRank
open scoped BigOperators

variable {S : Type} [Fintype S] [DecidableEq S]

noncomputable def ports (A : Axis) (U : Finset S) : Format S :=
  fun s => ⟨s∈U → A.ix,by classical infer_instance⟩

noncomputable def copyTable (A : Axis) (U : Finset S) : Array (ports A U) := by
  classical exact fun z => if ∃a : A.ix,∀ (s : S) (h : s∈U),z s h=a then 1 else 0

structure Network (X : Format S) (n : ℕ) where
  signal : Fin n → Axis
  owner : Fin n → S
  sites : Fin n → Finset S
  origin : ∀i,owner i∈sites i
  gate : (i : Fin n) → (X (owner i)).ix → ((j : Fin n) → (j < i) → (owner i ∈ sites j) → (signal j).ix) → (signal i).ix
  output : (s : S) → (X s).ix → ((i : Fin n) → (s ∈ sites i) → (signal i).ix) → F₂

namespace Network

variable {X : Format S} {n : ℕ} (N : Network X n)

def execution (x : Labels X) (i : Fin n) : (N.signal i).ix :=
  N.gate i (x (N.owner i)) (fun j _hj _ => execution x j)
termination_by i.val
decreasing_by exact _hj

def result (x : Labels X) : F₂ := ∏s,N.output s (x s) (fun i _ => N.execution x i)

abbrev port : Fin n → Format S := fun i => ports (N.signal i) (N.sites i)
abbrev All := group N.port

private def copies := grouped N.port fun i => copyTable (N.signal i) (N.sites i)

def encoded (y : (i : Fin n) → (N.signal i).ix) : Labels N.All := fun _ i _ => y i

def decoded (z : Labels N.All) : (i : Fin n) → (N.signal i).ix := fun i => z (N.owner i) i (N.origin i)

private theorem copy_one (y : (i : Fin n) → (N.signal i).ix) : N.copies (N.encoded y)=1 := by
  classical
  unfold copies grouped
  apply Finset.prod_eq_one
  intro i _
  unfold copyTable
  apply if_pos
  exact ⟨y i,fun _ _ => rfl⟩

private theorem copy_zero {z : Labels N.All} (bad : z≠N.encoded (N.decoded z)) : N.copies z=0 := by
  classical
  by_contra h
  apply bad
  funext s i hs
  have hi : copyTable (N.signal i) (N.sites i) (fun s => z s i)≠0 := fun hz =>
    h (Finset.prod_eq_zero (mem_univ i) hz)
  unfold copyTable at hi
  split_ifs at hi with he
  · obtain ⟨a,ha⟩ := he
    exact (ha s hs).trans (ha (N.owner i) (N.origin i)).symm
  · exact False.elim (hi rfl)

private def valid (s : S) (x : (X s).ix) (z : (N.All s).ix) : Prop :=
  ∀ (j : Fin n) (hs : s=N.owner j),
    let zz := hs ▸ z
    let xx := hs ▸ x
    zz j (N.origin j)=N.gate j xx (fun i _ h => zz i h)

private noncomputable def localFactor (s : S) (z : (N.All s).ix) (x : (X s).ix) : F₂ := by
  classical exact if N.valid s x z then N.output s x z else 0

omit [Fintype S] in
private theorem valid_run (x : Labels X) (s : S) : N.valid s (x s) (N.encoded (N.execution x) s) := by
  intro j hs
  subst s
  exact execution.eq_1 N x j

omit [Fintype S] in
private theorem uniqueness (x : Labels X) (y : (i : Fin n) → (N.signal i).ix)
    (h : ∀s,N.valid s (x s) (N.encoded y s)) : y=N.execution x := by
  funext i
  induction i using (measure (fun a : Fin n => a.val)).wf.induction with
  | h i ih =>
    have he := h (N.owner i) i rfl
    change y i=N.gate i (x (N.owner i)) (fun j _ _ => y j) at he
    rw [he,execution.eq_1 N x i]
    congr 1
    funext j hj _
    exact ih j hj

private theorem term (x : Labels X) (z : Labels N.All) :
    N.copies z*(∏s,N.localFactor s (z s) (x s))=
      (by classical exact if z=N.encoded (N.execution x) then N.result x else 0) := by
  classical
  by_cases hit : z=N.encoded (N.execution x)
  · subst z
    rw [if_pos rfl,copy_one,one_mul]
    exact Finset.prod_congr rfl fun s _ => if_pos (valid_run N x s)
  rw [if_neg hit]
  by_cases hc : z=N.encoded (N.decoded z)
  · have notValid : ¬∀s,N.valid s (x s) (z s) := by
      intro H
      have he := N.uniqueness x (N.decoded z) (fun s => by rw [←hc]; exact H s)
      exact hit (hc.trans (congrArg N.encoded he))
    obtain ⟨s,hh⟩ := not_forall.mp notValid
    rw [Finset.prod_eq_zero (f:=fun t => N.localFactor t (z t) (x t)) (mem_univ s) (show N.localFactor s (z s) (x s)=0 from if_neg hh),mul_zero]
  · rw [copy_zero N hc,zero_mul]

/-- The sum over joint site labels has precisely the one complete execution
of the deterministic program. Local output factors may share any signals. -/
theorem realization : localMap N.localFactor N.copies=N.result := by
  classical
  funext x
  unfold localMap
  simp_rw [term]
  simp

/-- The normalized product-price budget is derived from actual copies,
actual label consistency at all producers and consumers, and local maps. -/
theorem bound (P : Spectral S) :
    P.value X N.result ≤ ∏i,P.value (N.port i) (copyTable (N.signal i) (N.sites i)) := by
  rw [←N.realization]
  exact (P.restrict N.localFactor N.copies).trans (grouped_bound P n N.port _)

end Network

/-- The external mean-width price of one copy shared over its specific
nonempty set of sites, represented with a trivial axis at all other sites. -/
structure CopyPrices (S : Type) [Fintype S] [DecidableEq S] extends Spectral S where
  width : Finset S → ℝ
  positive : 0<width univ
  copy : ∀(A : Axis) (U : Finset S),0<Fintype.card A.ix → U.Nonempty →
    value (ports A U) (copyTable A U)=
      (2:ℝ)^(width U*EuclideanCuts.logDim (Fintype.card A.ix)/width univ)

theorem network_price {X : Format S} {n : ℕ} (P : CopyPrices S) (N : Network X n)
    (hA : ∀i,0<Fintype.card (N.signal i).ix) :
    P.value X N.result ≤ (2:ℝ)^((∑i,P.width (N.sites i)*EuclideanCuts.logDim (Fintype.card (N.signal i).ix))/P.width univ) := by
  apply (N.bound P.toSpectral).trans_eq
  simp_rw [show ∀i,P.value (N.port i) (copyTable (N.signal i) (N.sites i))=
    (2:ℝ)^(P.width (N.sites i)*EuclideanCuts.logDim (Fintype.card (N.signal i).ix)/P.width univ) from
    fun i => P.copy _ _ (hA i) ⟨N.owner i,N.origin i⟩]
  rw [Finset.sum_div,Real.rpow_sum_of_pos (by norm_num)]

/-- The logarithmic price on a positive-valued output table. The
normalized bound also covers the zero table without taking a logarithm. -/
theorem network_log_price {X : Format S} {n : ℕ} (P : CopyPrices S) (N : Network X n)
    (hA : ∀i,0<Fintype.card (N.signal i).ix) (pos : 0<P.value X N.result) :
    P.width univ*Real.logb 2 (P.value X N.result) ≤
    ∑i,P.width (N.sites i)*EuclideanCuts.logDim (Fintype.card (N.signal i).ix) := by
  have h := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) pos).mpr (network_price P N hA)
  simpa [mul_comm] using (le_div_iff₀ P.positive).mp h

#print axioms Network.realization
#print axioms Network.bound
#print axioms network_price
#print axioms network_log_price

end

end Paper7.SignalPrice
