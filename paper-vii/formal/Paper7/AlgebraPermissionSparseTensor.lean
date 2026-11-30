import Paper7.AlgebraPermissionSparseOrdering

/-! Joint triangular isolation on the independently attainable sparse
product. A numerator divisible at every true combination has each one of
its mixed Newton terms divisible at every true combination. -/
namespace Paper7.SparseTensor
open Finset Polynomial SparseOrdering
variable {R I:Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I] {S:I→Type}
  [∀i,Fintype (S i)] [∀i,Nonempty (S i)] (allDiv:∀x y:R,x∣y∨y∣x) (z:∀i,S i→R)

omit [IsDomain R] in
theorem triangular {T:Type} [Fintype T] [Nonempty T] (x:T→R) {j n:ℕ} (less:j<n):
    (factor allDiv x n).eval (node allDiv x j)=0:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    change (factor allDiv x n*(X-C (node allDiv x n))).eval _=0
    rw [eval_mul,eval_sub,eval_X,eval_C]
    by_cases e:j=n
    · simp [e]
    · rw [ih (by omega),zero_mul]

abbrev Index (I:Type) (n:ℕ):=I→Fin n
noncomputable def term {n:ℕ} (weight:Index I n→R) (k:Index I n) (s:(i:I)→S i):R:=
  weight k*∏i,(factor allDiv (z i) (k i).val).eval (z i (s i))

omit [IsDomain R] in
theorem termwise {n:ℕ} (weight:Index I n→R) (M:R)
    (full:∀s,M∣∑k:Index I n,term allDiv z weight k s):
    ∀(k:Index I n) (s:(i:I)→S i),M∣term allDiv z weight k s:=by
  classical
  let degree (k:Index I n):=∑i,(k i).val
  suffices h:∀e:ℕ,∀k:Index I n,degree k=e→∀s,M∣term allDiv z weight k s by
    exact fun k=>h _ k rfl
  intro e
  induction e using Nat.strong_induction_on with
  | h e prev=>
    intro k deg s
    let b (i:I):S i:=best allDiv (z i) (factor allDiv (z i) (k i).val)
    have other (j:Index I n) (ne:j≠k):M∣term allDiv z weight j b:=by
      by_cases comparable:∀i,(j i).val≤(k i).val
      · have strict:∃i,(j i).val<(k i).val:=by
          by_contra! eq_
          exact ne (funext (fun i=>Fin.ext (by have le:=comparable i;have ge:=eq_ i;omega)))
        have lt:degree j<degree k:=Finset.sum_lt_sum (fun i _=>comparable i) (by obtain ⟨i,hi⟩:=strict;exact ⟨i,mem_univ i,hi⟩)
        exact prev _ (lt.trans_eq deg) j rfl b
      · push_neg at comparable
        obtain ⟨i,hi⟩:=comparable
        have zero:(factor allDiv (z i) (j i).val).eval (z i (b i))=0:=triangular allDiv (z i) hi
        have gone:(∏t,(factor allDiv (z t) (j t).val).eval (z t (b t)))=0:=prod_eq_zero (mem_univ i) zero
        simp only [term,gone,mul_zero,dvd_zero]
    have hsum:=full b
    have erased:M∣∑j∈univ.erase k,term allDiv z weight j b:=
      dvd_sum (fun j mem=>other j (mem_erase.mp mem).1)
    rw [←sum_erase_add _ _ (mem_univ k)] at hsum
    have diagonal:M∣term allDiv z weight k b:=(dvd_add_right erased).mp hsum
    apply diagonal.trans
    exact mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ (fun i _=>best_dvd allDiv (z i) (factor allDiv (z i) (k i).val) (s i)))

#print axioms triangular
#print axioms termwise
end Paper7.SparseTensor
