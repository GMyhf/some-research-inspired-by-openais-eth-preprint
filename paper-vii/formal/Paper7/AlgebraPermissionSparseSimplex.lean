import Paper7.AlgebraPermissionSparseLoss
import Paper7.AlgebraPermissionSparseProductPoly
import Paper7.FinitePrecisionSparseBounds

/-! Terminal indices on independent sparse scalar sets. Each step through
one residue alphabet contributes a uniformizer, so the joint surviving
quotients form a single simplex with a radix digit per coordinate. -/
namespace Paper7.SparseSimplex
open Finset Polynomial SparseOrdering SparseTensor SparseRadix SparseProductPoly
variable {I:Type} [Fintype I] [DecidableEq I] {n q p:ℕ}
abbrev Active (I:Type) [Fintype I] (n q p:ℕ):={k:Index I n//(∑i,(k i).val/q)<p}

private def bag (k:Active I n q p):Sym (Option I) (p-1):=by
  let h:=∑i,Multiset.replicate ((k.val i).val/q) (some i)
  refine ⟨h+Multiset.replicate (p-1-h.card) none,?_⟩
  have d:h.card=∑i,(k.val i).val/q:=by simp [h,Multiset.card_sum]
  have less:=k.property;simp only [Multiset.card_add,Multiset.card_replicate];omega

private theorem counts (k:Active I n q p) (i:I):(bag k).val.count (some i)=(k.val i).val/q:=by
  simp [bag,Multiset.count_replicate,Multiset.count_sum']

theorem size (hq:0<q) (hp:0<p):
    Fintype.card (Active I n q p)≤q^(Fintype.card I)*(Fintype.card I+p-1).choose (Fintype.card I):=by
  classical
  let pack (k:Active I n q p):(I→Fin q)×Sym (Option I) (p-1):=
    (fun i=>⟨(k.val i).val%q,Nat.mod_lt _ hq⟩,bag k)
  have inj:Function.Injective pack:=by
    intro x y h;apply Subtype.ext;funext i;apply Fin.ext
    have lo:=congrArg (fun t:(I→Fin q)×Sym (Option I) (p-1)=>(t.1 i).val) h
    have hi:=congrArg (fun t:(I→Fin q)×Sym (Option I) (p-1)=>t.2.val.count (some i)) h
    simp only [pack,counts] at hi lo
    exact (Nat.mod_add_div (x.val i).val q).symm.trans ((congrArg₂ (fun a b=>a+q*b) lo hi).trans (Nat.mod_add_div (y.val i).val q))
  have h:=Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Sym.card_sym_eq_choose,Fintype.card_option] at h
  rw [show Fintype.card I+1+(p-1)-1=Fintype.card I+p-1 by omega,
    Nat.choose_symm_of_eq_add (show Fintype.card I+p-1=(p-1)+Fintype.card I by omega)] at h
  exact h

variable {R D:Type} [CommRing R] [IsDomain R] [Fintype D] [Nonempty D] {π:R} (sys:Digits π D)
  {S:I→Type} [∀i,Fintype (S i)] [∀i,Nonempty (S i)] (allDiv:∀x y:R,x∣y∨y∣x) (z:∀i,S i→R)
noncomputable def row (k:Index I n) (s:(i:I)→S i):R:=∏i,(factor allDiv (z i) (k i).val).eval (z i (s i))

omit [Nonempty D] [DecidableEq I] in
include sys in
theorem vanishes (k:Index I n) (h:p≤∑i,(k i).val/Fintype.card D) (s:(i:I)→S i):π^p∣row allDiv z k s:=by
  have all_:=prod_dvd_prod_of_dvd (s:=(univ:Finset I)) (fun i=>π^((k i).val/Fintype.card D)) (fun i=>(factor allDiv (z i) (k i).val).eval (z i (s i))) (fun i _=>SparseLoss.blocks allDiv (z i) sys (k i).val (s i))
  rw [prod_pow_eq_pow_sum] at all_
  exact (pow_dvd_pow π h).trans all_

include sys in
theorem features (hp:0<p) (P:Poly R I):
    ∃c:Active I (Fintype.card D*p) (Fintype.card D) p→R,∀s,
      π^p∣eval P (fun i=>z i (s i))-∑k,row allDiv z k.val s*c k:=by
  classical
  let n:=Fintype.card D*p
  let V:=shorten sys p P
  let W:Index I n→R:=weight allDiv z V
  refine ⟨fun k=>W k.val,?_⟩
  intro s
  let g (k:Index I n):=row allDiv z k s*W k
  have full:eval V (fun i=>z i (s i))=∑k,g k:=by
    simpa only [g,W,term,row,mul_comm] using original allDiv z V (short sys hp P) s
  have dead:π^p∣∑k:{k:Index I n//¬(∑i,(k i).val/Fintype.card D)<p},g k.val:=by
    apply dvd_sum;intro k _
    exact (vanishes sys allDiv z k.val (by have h:=k.property;omega) s).mul_right _
  have near:=same sys p P (fun i=>z i (s i))
  change π^p∣eval P _-eval V _ at near
  rw [full,←Fintype.sum_subtype_add_sum_subtype (fun k:Index I n=>(∑i,(k i).val/Fintype.card D)<p)] at near
  convert dvd_add near dead using 1
  dsimp only [g];ring

#print axioms size
#print axioms vanishes
#print axioms features
end Paper7.SparseSimplex
