import Paper7.QuantumPolynomialKernel
import Paper7.QuantumOutputHeight

/-! Every locally published tensor coefficient has a linear bit bound;
the proof follows every update of the evolving wire matrices and every
matrix reset at an actual two-wire gate. -/
namespace Paper7.QuantumPolynomial
open QuantumCyclotomic QuantumGates QuantumSegments QuantumFrontier QuantumCircuit QuantumNetwork
def Limited (F:Form n) (k:ℕ):Prop:=∀i y x,height (F.mat i y x)≤2^k
theorem identity_height (a b:Bool):height (ident a b)≤1:=by cases a <;>cases b <;>decide
theorem pushed {F:Form n} (g:Single) (i:Fin n) {k:ℕ} (old:Limited F k):Limited (QuantumNetwork.push F i g) (k+1):=by
  intro j y x;by_cases eq:j=i
  · subst j
    have tap (b:Bool):height (mul (single g y b) (F.mat i b x))≤2^k:=
      (height_mul ..).trans ((Nat.mul_le_mul (single_height g y b) (old i b x)).trans_eq (Nat.one_mul _))
    simp only [QuantumNetwork.push,Function.update_self,comp]
    exact (height_add ..).trans ((Nat.add_le_add (tap false) (tap true)).trans_eq (by rw [pow_succ];omega))
  · simp only [QuantumNetwork.push,Function.update_of_ne eq]
    exact (old j y x).trans (Nat.pow_le_pow_right (by decide) (by omega))
theorem cleared {F:Form n} (i j:Fin n) (r k:ℕ) (old:Limited F k):Limited (reset F r i j) k:=by
  intro a y x
  have I:height (ident y x)≤2^k:=(identity_height ..).trans (Nat.two_pow_pos _)
  simp only [reset,set2,Function.update_apply];split_ifs <;>first | exact I | exact old a y x
theorem compiled_height (gs:List (Gate n)) (r k:ℕ) (F:Form n) (y:Basis n) (old:Limited F k) (s:ℕ→Bool):
    ∀t∈compile gs r F y,height (tensor t s)≤2^(k+gs.length+1):=by
  induction gs generalizing F r k with
  | nil=>
    intro t ht;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    exact (old i _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  | cons g gs ih=>
    cases g with
    | single i g=>
      intro t ht
      have h:=ih r (k+1) (QuantumNetwork.push F i g) (pushed g i old) t ht
      simpa only [List.length_cons,show k+1+gs.length+1=k+(gs.length+1)+1 by omega] using h
    | double i j ne g=>
      intro t ht
      change t∈_::_::_::_ at ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl|rfl|rfl|ht
      · exact (old i _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (old j _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · exact (pair_height g _ _).trans (show 2^1≤2^(k+(_::gs).length+1) from Nat.pow_le_pow_right (by decide) (by omega))
      · exact (ih (r+1) k (reset F r i j) (cleared i j r k old) t ht).trans (Nat.pow_le_pow_right (by decide) (by rw [List.length_cons];omega))
theorem locals (gs:List (Gate n)) (x y:Basis n) (i:Fin (list_ gs x y).length) (s:Internal gs) (j:Fin 4):
    ((entries gs x y i s) j).natAbs≤2^(gs.length+1):=by
  have coord (z:Word):((coords z) j).natAbs≤height z:=by fin_cases j <;>simp [coords,height] <;>omega
  have start_:Limited (QuantumNetwork.start x) 0:=fun _ a b=>identity_height a b
  have h:=compiled_height gs 0 0 (QuantumNetwork.start x) y start_ (extend s) _ (List.getElem_mem (l:=list_ gs x y) i.isLt)
  exact (coord _).trans (by simpa only [Nat.zero_add] using h)
#print axioms locals
end Paper7.QuantumPolynomial
