import Paper7.MainScalarJets
import Paper7.MainMarkedScan

/-! Emission of one actual representative-search/restricted-fiber tuple as
a binary scalar-expression schedule. All branching decisions depend only on
the physical layout, the supplied word and fixed Boolean coordinates. -/

namespace Paper7.MainScalar
open scoped BigOperators Polynomial
open TreeDescent FiniteArithmetic MainScan

variable {G I:Type} [Fintype G] [DecidableEq G] {W M:G→Type} [∀g,Fintype (W g)] [∀g,DecidableEq (W g)]
  [∀g,Fintype (M g)] [∀g,DecidableEq (M g)]
variable {K A:Type} [CommRing K] [CommRing A]

noncomputable def tupleExpr (order:∀g,Enumeration (W g)) (mu:∀g,W g→M g) (allowed:∀g,Finset (W g))
    (e:G→Words W→Expr K I) (y:Words M) : Expr K I :=
  if all:∀g,(first order mu y g).1.isSome then
    let rep (g:G) := (first order mu y g).1.get (all g)
    finiteProd (fun g => finiteSum (fun u:selected mu allowed y g => e g (Function.update rep g u.val)))
  else .atom (.inr 0)

omit [∀g,Fintype (M g)] in
theorem tuple_eval (f:K→+*A) (x:I→A) (order:∀g,Enumeration (W g)) (mu:∀g,W g→M g)
    (allowed:∀g,Finset (W g)) (e:G→Words W→Expr K I) (y:Words M) :
    (tupleExpr order mu allowed e y).evalMap f x=
      (tupleScan order mu allowed (fun g a => (e g a).evalMap f x) y).1 := by
  classical
  unfold tupleExpr tupleScan
  dsimp only
  split
  next h =>
    rw [finiteProd_map]
    apply Finset.prod_congr rfl
    intro g _
    rw [finiteSum_map,second,accumulate_value _ _ _ (order g).nodup,rows_all]
    let rep g := (first order mu y g).1.get (h g)
    let v (u:W g) := (e g (Function.update rep g u)).evalMap f x
    change (∑j:selected mu allowed y g,v j.val)=_
    rw [Finset.sum_coe_sort]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext a
    simp [selected,and_comm]
  next => simp [Expr.evalMap,Wire.evalMap]

omit [∀g,DecidableEq (W g)] [∀g,Fintype (M g)] in
theorem tuple_ops (order:∀g,Enumeration (W g)) (mu:∀g,W g→M g)
    (allowed:∀g,Finset (W g)) (e:G→Words W→Expr K I) (y:Words M) (H a:ℕ)
    (cap:∀g x,(e g x).ops≤H) (sizes:∀g,Fintype.card (W g)≤a) :
    (tupleExpr order mu allowed e y).ops≤Fintype.card G*(a*(H+1)+1) := by
  classical
  unfold tupleExpr
  split
  next all =>
    rw [finiteProd_ops]
    let rep (g:G) := (first order mu y g).1.get (all g)
    have localBound (g:G) :
        (finiteSum fun u:selected mu allowed y g => e g (Function.update rep g u.val)).ops≤a*(H+1) := by
      rw [finiteSum_ops]
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (u:selected mu allowed y g) _ =>
        cap g (Function.update rep g u.val))
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at h
      have cnt : Fintype.card (selected mu allowed y g)≤a := (Fintype.card_coe ..).le.trans ((Finset.card_le_univ _).trans (sizes g))
      nlinarith [Nat.mul_le_mul_right H cnt]
    have total := Finset.sum_le_sum (s := Finset.univ) (fun g _ => localBound g)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at total
    apply (Nat.add_le_add_right total _).trans_eq
    ring
  next => simp [Expr.ops]

theorem sum_bound {J:Type} [Fintype J] (e:J→Expr K I) (B:ℕ) (h:∀j,(e j).ops≤B) :
    (finiteSum e).ops≤Fintype.card J*(B+1) := by
  have v := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [finiteSum_ops]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at v
  nlinarith only [v]

theorem prod_bound {J:Type} [Fintype J] (e:J→Expr K I) (B:ℕ) (h:∀j,(e j).ops≤B) :
    (finiteProd e).ops≤Fintype.card J*(B+1) := by
  have v := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [finiteProd_ops]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at v
  nlinarith only [v]

end Paper7.MainScalar

#print axioms Paper7.MainScalar.tuple_eval
#print axioms Paper7.MainScalar.tuple_ops
