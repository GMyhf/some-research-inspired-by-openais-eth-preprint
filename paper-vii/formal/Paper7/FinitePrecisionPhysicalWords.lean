import Paper7.FinitePrecisionPhysicalChart
import Paper7.FinitePrecisionWalkEmitter
import Paper7.FinitePrecisionHermiteWord

/-! Binary generation of a Taylor coefficient for a physical replacement
row together with its known positive denominator. The integer walk and all
polynomial coefficients are produced by the circuit itself. -/

namespace Paper7.PhysicalWord
open WordSimulation BinaryPanel HermiteEmitter HermiteEmitter.Expr MainLayout PhysicalChart Polynomial
open scoped BigOperators Polynomial

variable {D Q B J:ℕ} {A V I F K:Type} [LinearOrder A] [Fintype A]
variable [DecidableEq V] {target:I→V} {owner:I→F}
variable (e:Label (Fin Q) A≃Fin D) (P:Packing (Fin Q) A V I F K target owner)

def coefficient {Z:Type} (J B:ℕ) (p:Expr) (j:Fin J) : Code Z B :=
  (lower J B p).project (fun l=>(j,l))

theorem coefficient_run {Z:Type} (p:Expr) (j:Fin J) (x:Z→Bool) :
    (coefficient J B p j).run x=enc B (p.poly.coeff j.val) := by
  funext l;change (lower J B p).run x (j,l)=_;rw [lower_run];rfl

theorem coefficient_cost {Z:Type} (p:Expr) (j:Fin J) :
    (coefficient (Z:=Z) J B p j).gates≤p.nodes*panelBudget J B := by
  rw [coefficient,Block.gates_project];exact lower_cost _

def item (t:ℤ) (i:I) (v:V) (j:Fin J) (y:Fin D) : Code (Port D B) B :=
  if selected e P i v y then bind .mul (.wire (fun l=>(y,l)))
    (coefficient J B (beta t (mismatch (P.place i).2 (e.symm y))) j)
  else literal B 0

omit [Fintype A] in
theorem item_run (t:ℤ) (i:I) (v:V) (j:Fin J) (z:Fin D→ℤ) (y:Fin D) :
    (item (B:=B) e P t i v j y).run (state B z)=
      enc B (if selected e P i v y then z y*(beta t (mismatch (P.place i).2 (e.symm y))).poly.coeff j.val else 0) := by
  by_cases h:selected e P i v y
  · rw [item,if_pos h,if_pos h];exact bind_run .mul _ _ _ rfl (coefficient_run ..)
  · rw [item,if_neg h,if_neg h,literal_run]

omit [Fintype A] in
theorem item_cost (t:ℤ) (i:I) (v:V) (j:Fin J) (y:Fin D) :
    (item (B:=B) e P t i v j y).gates≤B+(8*Q+3)*panelBudget J B+gateBudget B := by
  by_cases h:selected e P i v y
  · rw [item,if_pos h]
    apply (bind_cost ..).trans
    rw [Block.gates,zero_add]
    have c: (coefficient (Z:=Port D B) J B (beta t (mismatch (P.place i).2 (e.symm y))) j).gates≤
        (8*Q+3)*panelBudget J B:=(coefficient_cost ..).trans (Nat.mul_le_mul_right _ (beta_nodes ..))
    omega
  · rw [item,if_neg h,literal_cost];omega

def diagonal (B:ℕ) (k:ℕ) (i:I) (v:V) (j:Fin J) : Code (Port D B) B :=
  if v=target i then coefficient J B (common k Q) j else literal B 0

theorem diagonal_run (k:ℕ) (i:I) (v:V) (j:Fin J) (z:Fin D→ℤ) :
    (diagonal (target:=target) (Q:=Q) B k i v j).run (state B z)=
      enc B (if v=target i then (common k Q).poly.coeff j.val else 0) := by
  by_cases h:v=target i
  · rw [diagonal,if_pos h,if_pos h,coefficient_run]
  · rw [diagonal,if_neg h,if_neg h,literal_run]

theorem diagonal_cost (k:ℕ) (i:I) (v:V) (j:Fin J) :
    (diagonal (target:=target) (D:=D) (Q:=Q) B k i v j).gates≤B+(2*(k+Q)+3)*panelBudget J B := by
  by_cases h:v=target i
  · rw [diagonal,if_pos h]
    exact ((coefficient_cost ..).trans (Nat.mul_le_mul_right _ (common_nodes ..))).trans (by omega)
  · rw [diagonal,if_neg h,literal_cost];omega

def numerator (t:ℤ) (k:ℕ) (i:I) (v:V) (j:Fin J) : Code (Port D B) B :=
  bind .add (diagonal (target:=target) (Q:=Q) B k i v j) (accumulate D (item e P t i v j))

def pair (B:ℕ) (t:ℤ) (lo k:ℕ) (i:I) (v:V) (j:Fin J) :
    Block (Unit×Fin B) (Fin B⊕Fin B) :=
  .seq (IntegerCircuit.compile B (WalkEmitter.matrix e lo k (P.place i).2))
    (.fork (numerator e P t k i v j) (HermiteWord.originWord B (common k Q)))

omit [Fintype A] in
theorem numerator_cost (t:ℤ) (k:ℕ) (i:I) (v:V) (j:Fin J) :
    (numerator (B:=B) e P t k i v j).gates≤
      (B+(2*(k+Q)+3)*panelBudget J B)+(B+D*gateBudget B+
      D*(B+(8*Q+3)*panelBudget J B+gateBudget B))+gateBudget B := by
  apply (bind_cost ..).trans
  apply Nat.add_le_add_right
  apply Nat.add_le_add (diagonal_cost ..)
  apply (sum_cost ..).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑_y:Fin D,(B+(8*Q+3)*panelBudget J B+gateBudget B):=Finset.sum_le_sum (fun y _=>item_cost e P t i v j y)
    _ = _:=by simp

variable [Fintype V]

omit [Fintype V] in
theorem pair_run (t:ℤ) (lo k:ℕ) (i:I) (v:V) (j:Fin J) (x:Unit→ℤ) :
    (pair e P B t lo k i v j).run (IntegerCircuit.words B x)=
      Sum.elim (enc B ((taylor t (intPhysical P lo k i v)).coeff j.val)) (enc B ((k.factorial*Q.factorial:ℕ):ℤ)) := by
  let z:=fun y:Fin D=>intMatrix lo k (P.place i).2 (e.symm y)
  have hm:IntegerCircuit.words B ((WalkEmitter.matrix e lo k (P.place i).2).run x)=state B z:=by
    funext p;exact congrFun (congrArg (enc B) (WalkEmitter.matrix_run e lo k (P.place i).2 x p.1)) p.2
  change Sum.elim ((numerator e P t k i v j).run _) ((HermiteWord.originWord B (common k Q)).run _)=_
  rw [IntegerCircuit.run,hm];congr 1
  · rw [physical e P]
    exact bind_run .add _ _ _ (diagonal_run k i v j z)
      (sum_run _ _ _ _ (item_run e P t i v j z))
  · rw [HermiteWord.origin_run,scalar_spec,common_poly,eval_C]

omit [Fintype V] [Fintype A] in
theorem pair_cost (t:ℤ) (lo k:ℕ) (i:I) (v:V) (j:Fin J) :
    (pair e P B t lo k i v j).gates≤
      2+D*(k*(D*(3*Q+5))+1)*gateBudget B+
      ((B+(2*(k+Q)+3)*panelBudget J B)+(B+D*gateBudget B+
      D*(B+(8*Q+3)*panelBudget J B+gateBudget B))+gateBudget B)+
      (2*(k+Q)+3)*panelBudget 1 B := by
  have m:=IntegerCircuit.cost (B:=B) (WalkEmitter.matrix e lo k (P.place i).2)
  rw [WalkEmitter.matrix_cost] at m
  have n:=numerator_cost (B:=B) e P t k i v j
  have den: (HermiteWord.originWord (I:=Port D B) B (common k Q)).gates≤(2*(k+Q)+3)*panelBudget 1 B:=
    (HermiteWord.origin_cost ..).trans (Nat.mul_le_mul_right _ (common_nodes ..))
  change _+(_+_)≤_
  omega

#print axioms pair_run
#print axioms pair_cost
end Paper7.PhysicalWord
