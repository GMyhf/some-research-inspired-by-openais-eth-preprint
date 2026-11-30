import Paper7.AlgebraPermissionSparseAtlas
import Paper7.FinitePrecisionPromiseStages

/-! The sparse scalar refinement depends only on the attained input and the
schedule. Backward precision propagation pays each phase once. Every
receiver column, even with different topology, uses this same atlas. -/
namespace Paper7.SparseSchedule
open Finset Polynomial SparseRadix SparseAtlas
variable {R D I S:Type} [CommRing R] [IsDomain R] [Fintype S] [Nonempty S] [DecidableEq S]
  [Fintype D] [DecidableEq D] [Nonempty D] {π:R} (sys:Digits π D) (allDiv:∀x y:R,x∣y ∨ y∣x) (nz:π≠0)

noncomputable def order (π:R) (raw:I→S→R):List ℕ→Subalgebra R (S→R)
  | []=>Algebra.adjoin R (Set.range raw)
  | a::L=>phase π a (order π raw L)

/-- Radix size is the number of genuine scalar residues. -/
def bound (q P:ℕ) (L:List ℕ):ℕ:=(L.map (fun a=>1+q*(q-1)*a*P)).prod

include sys allDiv nz in
theorem atlas (z:S→R) (raw:I→S→R) (inputs:∀i,∃P:R[X],∀s,raw i s=P.eval (z s))
    (L:List ℕ) (p P:ℕ) (hp:0<p) (budget:p+L.sum≤P):
    ∃A:Atlas R S,Fintype.card A.Cells≤bound (Fintype.card D) P L ∧ order π raw L≤localAlgebra A π p:=by
  induction L generalizing p with
  | nil=>
    refine ⟨plain z,by simp [plain,bound],?_⟩
    apply Algebra.adjoin_le
    rintro f ⟨i,rfl⟩ _
    obtain ⟨F,h⟩:=inputs i
    exact ⟨F,fun s _=>by change _∣raw i s-F.eval (z s);rw [h,sub_self];exact dvd_zero _⟩
  | cons a L ih=>
    have spend:p+a+L.sum≤P:=by simpa only [List.sum_cons,Nat.add_assoc] using budget
    obtain ⟨A,small,h⟩:=ih (p+a) (by omega) spend
    refine ⟨refine_ A sys allDiv nz a p,?_,phase_le A sys allDiv nz a p hp _ h⟩
    apply (SparseAtlas.count A sys allDiv nz a p).trans
    have compare:1+(Fintype.card D-1)*a*(Fintype.card D*(p+a))≤1+Fintype.card D*(Fintype.card D-1)*a*P:=by
      apply Nat.add_le_add_left
      calc
        _=Fintype.card D*(Fintype.card D-1)*a*(p+a):=by ring
        _≤_:=Nat.mul_le_mul_left _ (by omega)
    exact (Nat.mul_le_mul small compare).trans_eq (by simp [bound,mul_comm])

omit [Fintype S] [Nonempty S] [DecidableEq S] in
theorem dyadic_order (raw:I→S→ℤ) (L:List ℕ):
    order (2:TruncatedProbeMenu.Base) (fun i s=>(raw i s:TruncatedProbeMenu.Base)) L=PromisePrecision.scheduleOrder raw L:=by
  induction L with
  | nil=>rfl
  | cons a L ih=>rw [order,ih];rfl

theorem dyadic_atlas (z:S→TruncatedProbeMenu.Base) (raw:I→S→ℤ)
    (inputs:∀i,∃P:TruncatedProbeMenu.Base[X],∀s,(raw i s:TruncatedProbeMenu.Base)=P.eval (z s))
    (L:List ℕ) (p:ℕ) (hp:0<p):
    ∃A:Atlas TruncatedProbeMenu.Base S,Fintype.card A.Cells≤bound 2 (p+L.sum) L ∧
      PromisePrecision.scheduleOrder raw L≤localAlgebra A 2 p:=by
  have nz:(2:TruncatedProbeMenu.Base)≠0:=by simpa using PromisePrecision.two_pow_ne_zero 1
  obtain ⟨A,h,f⟩:=atlas SparseRadix.binary SparseOrdering.dyadic nz z _ inputs L p (p+L.sum) hp le_rfl
  exact ⟨A,by simpa using h,(dyadic_order raw L) ▸ f⟩

#print axioms atlas
#print axioms dyadic_atlas
end Paper7.SparseSchedule
