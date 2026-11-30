import Paper7.AlgebraPermissionSparseMixedTerm

/-! The common one-phase sparse-product theorem. Every quotient exponent
up to the cap and every polynomial receiver numerator on the attained
Cartesian product use the same independent coordinate refinements. -/
namespace Paper7.SparseMixedStep
open Finset Polynomial SparseOrdering SparseTensor SparseRadix SparseLeaf SparseProductPoly SparseMixedTerm
variable {R I D:Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I] {S:I→Type}
  [∀i,Fintype (S i)] [∀i,Nonempty (S i)] [∀i,DecidableEq (S i)]
  [Fintype D] [DecidableEq D] [Nonempty D] {π:R} (sys:Digits π D)
  (allDiv:∀x y:R,x∣y∨y∣x) (z:∀i,S i→R) (nz:π≠0)

theorem quotient {a b p:ℕ} (cap:b≤a) (hp:0<p) (f:((i:I)→S i)→R) (P:Poly R I)
    (source:∀s,π^(p+a)∣π^b*f s-eval P (fun i=>z i (s i)))
    (w:(i:I)→Label sys allDiv (z i) a (Fintype.card D*(p+a))):
    ∃G:Poly R I,∀s, (∀i,address sys allDiv (z i) a _ (s i)=w i)→
      π^p∣f s-eval G (fun i=>coord sys allDiv (z i) nz a (Fintype.card D*(p+a)) (s i)):=by
  classical
  let n:=Fintype.card D*(p+a)
  let T:=shorten sys (p+a) P
  let c:Index I n→R:=weight allDiv z T
  have full (s:(i:I)→S i):π^(p+a)∣π^b*f s-∑k:Index I n,term allDiv z c k s:=by
    have h:=dvd_add (source s) (same sys (p+a) P (fun i=>z i (s i)))
    rw [←original allDiv z T (short sys (by omega:0<p+a) P) s]
    convert h using 1;ring
  have legal (s:(i:I)→S i):π^b∣∑k:Index I n,term allDiv z c k s:=by
    have h:=((pow_dvd_pow π (by omega:b≤p+a)).trans (full s))
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_right (π^b) (f s)) h
  have per:=termwise allDiv z c (π^b) legal
  choose v G law using fun k=>term_quotient sys allDiv z nz cap w c k (per k)
  let out:Poly R I:=⟨Index I n,inferInstance,v,G⟩
  refine ⟨out,?_⟩
  intro s hs
  let y (i:I):=coord sys allDiv (z i) nz a n (s i)
  have eq_:(∑k:Index I n,term allDiv z c k s)=π^b*eval out y:=by
    change _=π^b*∑k:Index I n,v k*∏i,(G k i).eval (y i)
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun k _=>law k s hs)
  have h:=full s
  rw [eq_,←mul_sub] at h
  apply (mul_dvd_mul_iff_left (pow_ne_zero b nz)).mp
  rw [←pow_add]
  exact (pow_dvd_pow π (by omega:b+p≤p+a)).trans h

#print axioms quotient
end Paper7.SparseMixedStep
