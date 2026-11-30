import Paper7.NativeDfsRectangle

namespace Paper7.NativeDfsBudget.Rectangle
open NativeModeCount
open scoped BigOperators

def candidates (C n m:ℕ):Finset (List ℕ):=(entries (weights C n) n m).toFinset

theorem feasible {C n m:ℕ} (x:candidates C n m):
    x.val.length=C*n ∧ x.val.sum≤m ∧ cost (weights C n) x.val≤n:=by
  have h:x.val∈entries (weights C n) n m:=List.mem_toFinset.mp x.property
  simpa only [length_weights] using (membership _ _ _ _).mp h

def encode {C n m:ℕ} (x:candidates C n m):Menu C n n:=by
  let len:=(feasible x).1
  let f:=bits C n x.val len
  have budget:(∑c:Fin C,∑j:Fin n,(j.val+1)*f c j)≤n:=by
    rw [←weighted (C:=C) (n:=n) x.val len];exact (feasible x).2.2
  have digit (c:Fin C) (j:Fin n):f c j≤n:=by
    calc
      f c j≤(j.val+1)*f c j:=Nat.le_mul_of_pos_left _ (by omega)
      _≤∑j':Fin n,(j'.val+1)*f c j':=Finset.single_le_sum (f:=fun j':Fin n=>(j'.val+1)*f c j') (fun _ _=>Nat.zero_le _) (Finset.mem_univ j)
      _≤∑c':Fin C,∑j':Fin n,(j'.val+1)*f c' j':=Finset.single_le_sum
        (f:=fun c':Fin C=>∑j':Fin n,(j'.val+1)*f c' j') (fun _ _=>Nat.zero_le _) (Finset.mem_univ c)
      _≤n:=budget
  exact ⟨fun c j=>⟨f c j,Nat.lt_succ_of_le (digit c j)⟩,budget⟩

theorem unique (C n m:ℕ):Function.Injective (@encode C n m):=by
  intro x y eq_
  apply Subtype.ext
  rw [←recovered x.val (feasible x).1,←recovered y.val (feasible y).1]
  apply congrArg List.ofFn;funext i
  let c:Fin C:=(finProdFinEquiv.symm i).1;let j:Fin n:=(finProdFinEquiv.symm i).2
  exact congrArg (fun v:Menu C n n=>(v.val c j).val) eq_

theorem count (C n m:ℕ) (b:ℝ) (hb:0<b):
    ((entries (weights C n) n m).length:ℝ)≤Real.exp (b*n+2*C/b):=by
  have bound:=Fintype.card_le_of_injective _ (unique C n m)
  rw [Fintype.card_coe,candidates,List.toFinset_card_of_nodup (no_repeats ..)] at bound
  exact (show ((entries (weights C n) n m).length:ℝ)≤Fintype.card (Menu C n n) by exact_mod_cast bound).trans (full_count b hb ..)

theorem all_prefixes (C n m:ℕ) (b:ℝ) (hb:0<b):
    (traffic (weights C n) n m:ℝ)≤((C*n+1)*(m+2):ℕ)*Real.exp (b*n+2*C/b):=by
  have fee:=measured (weights C n) n m
  rw [length_weights] at fee
  calc
    _≤((C*n+1)*(m+2):ℕ)*((entries (weights C n) n m).length:ℝ):=by exact_mod_cast fee
    _≤_:=mul_le_mul_of_nonneg_left (count C n m b hb) (Nat.cast_nonneg _)

end Paper7.NativeDfsBudget.Rectangle
#print axioms Paper7.NativeDfsBudget.Rectangle.all_prefixes
