import Paper7.AlgebraPermissionSparseBall
import Paper7.AlgebraPermissionSparseDegree

/-! Nonempty fibers of the actual sparse scalar parameter. The new parameter
is the true affine quotient from a fixed attained point on its leaf. A
common refinement handles every legal numerator, at every allowed exponent. -/
namespace Paper7.SparseLeaf
open Finset Polynomial SparseOrdering SparseTrie SparseRadix SparseBall
variable {R D S:Type} [CommRing R] [IsDomain R] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype D] [DecidableEq D] [Nonempty D] {π:R} (sys:Digits π D) (allDiv:∀x y:R,x∣y ∨ y∣x) (z:S→R)

noncomputable def actual (a n:ℕ):Finset (List D):=univ.image (path sys allDiv z a n)
abbrev Label (a n:ℕ):=(actual sys allDiv z a n : Type)
noncomputable def address (a n:ℕ) (s:S):Label sys allDiv z a n:=⟨_,mem_image_of_mem _ (mem_univ s)⟩
omit [IsDomain R] [Fintype D] [Nonempty D] in
theorem onto (a n:ℕ):Function.Surjective (address sys allDiv z a n):=by
  rintro ⟨w,hw⟩
  obtain ⟨s,_,hs⟩:=mem_image.mp hw
  exact ⟨s,Subtype.ext hs⟩

omit [IsDomain R] in
theorem count (a n:ℕ):Fintype.card (Label sys allDiv z a n)≤1+(Fintype.card D-1)*a*n:=by
  rw [Fintype.card_coe]
  have sub:actual sys allDiv z a n⊆leaves (digit sys z) a 0 (marks allDiv z n):=by
    intro w hw;obtain ⟨s,_,rfl⟩:=mem_image.mp hw;exact visit _ _ _ _ _
  exact (card_le_card sub).trans ((budget _ _ _ _).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (mark_count allDiv z n)) _))

noncomputable def center {a n:ℕ} (w:Label sys allDiv z a n):S:=(onto sys allDiv z a n w).choose

omit [IsDomain R] [Fintype D] [Nonempty D] in
theorem centered {a n:ℕ} (w:Label sys allDiv z a n):address sys allDiv z a n (center sys allDiv z w)=w:=
  (onto sys allDiv z a n w).choose_spec

omit [Fintype D] [Nonempty D] in
theorem close (nz:π≠0) (a n:ℕ) (s:S):
    let w:=address sys allDiv z a n s
    π^w.val.length∣z s-z (center sys allDiv z w):=by
  dsimp only
  let w:=address sys allDiv z a n s
  have eq_:=congrArg Subtype.val (centered sys allDiv z w)
  have atCenter:=agrees (digit sys z) a 0 (marks allDiv z n) (center sys allDiv z w)
  change Agrees (digit sys z) (center sys allDiv z w) 0 (address sys allDiv z a n (center sys allDiv z w)).val at atCenter
  rw [eq_] at atCenter
  exact (path_congruence sys nz z s _ w.val 0 (agrees _ _ _ _ _)).mp atCenter

noncomputable def coord (nz:π≠0) (a n:ℕ) (s:S):R:=(close sys allDiv z nz a n s).choose

omit [Fintype D] [Nonempty D] in
theorem recover (nz:π≠0) (a n:ℕ) (s:S):
    let w:=address sys allDiv z a n s
    z s=z (center sys allDiv z w)+π^w.val.length*coord sys allDiv z nz a n s:=by
  dsimp only
  exact eq_add_of_sub_eq' (close sys allDiv z nz a n s).choose_spec

theorem quotient (nz:π≠0) {a b p:ℕ} (cap:b≤a) (hp:0<p) (f:S→R) (P:R[X])
    (source:∀s,π^(p+a)∣π^b*f s-P.eval (z s)) (w:Label sys allDiv z a (Fintype.card D*(p+a))):
    ∃Q:R[X],∀s,address sys allDiv z a (Fintype.card D*(p+a)) s=w→
      π^p∣f s-Q.eval (coord sys allDiv z nz a (Fintype.card D*(p+a)) s):=by
  let n:=Fintype.card D*(p+a)
  let H:=SparseDegree.truncate sys (p+a) P
  have low:H.natDegree<n:=SparseDegree.low sys _ (by omega) _
  have bound (s:S):π^(p+a)∣π^b*f s-H.eval (z s):=by
    have h:=dvd_add (source s) (SparseDegree.congruent sys (p+a) P (z s))
    convert h using 1;ring
  have legal (s:S):π^b∣H.eval (z s):=by
    have h:=((pow_dvd_pow π (by omega:b≤p+a)).trans (bound s))
    have d:=dvd_sub (dvd_mul_right (π^b) (f s)) h
    simpa only [sub_sub_cancel] using d
  let s₀:=center sys allDiv z w
  obtain ⟨Q,hQ⟩:=content sys allDiv z nz cap H low legal s₀
  refine ⟨Q,?_⟩
  intro s hs
  let y:=coord sys allDiv z nz a n s
  have eq₀:=congrArg Subtype.val (centered sys allDiv z w)
  change path sys allDiv z a n s₀=w.val at eq₀
  have hloc:=recover sys allDiv z nz a n s
  dsimp only at hloc
  change z s=z (center sys allDiv z (address sys allDiv z a n s))+π^(address sys allDiv z a n s).val.length*y at hloc
  rw [hs] at hloc
  have eval_:=congrArg (Polynomial.eval y) hQ
  simp only [eval_comp,affinity,eval_add,eval_C,eval_mul,eval_X,eq₀] at eval_
  change H.eval (z s₀+π^w.val.length*y)=π^b*Q.eval y at eval_
  rw [←hloc] at eval_
  have h:π^(p+a)∣π^b*(f s-Q.eval y):=by simpa only [mul_sub,←eval_] using bound s
  apply (mul_dvd_mul_iff_left (pow_ne_zero b nz)).mp
  rw [←pow_add]
  exact (pow_dvd_pow π (by omega:b+p≤p+a)).trans h

#print axioms count
#print axioms recover
#print axioms quotient
end Paper7.SparseLeaf
