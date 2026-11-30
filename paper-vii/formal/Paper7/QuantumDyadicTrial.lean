import Paper7.QuantumSurdComparison
import Mathlib.Algebra.Order.Floor.Ring

/-! Every dyadic interval decision uses the two actual integral
probability numerators. At depth t there is at most one interval on
which another independent fair random bit is requested. -/
namespace Paper7.QuantumDyadic
open QuantumSurd
inductive Decision where | zero | one | more deriving DecidableEq
def cell (p a:Pair) (t j:ℕ):Decision:=
  if compare (scale (j+1) p) (scale (2^t) a) then .zero
  else if compare (scale (2^t) a) (scale j p) then .one else .more
def walk (p a:Pair) (t j:ℕ):List Bool→Decision
  | []=>cell p a t j
  | b::bs=>match cell p a t j with
    | .zero=>.zero | .one=>.one | .more=>walk p a (t+1) (2*j+b.toNat) bs
theorem lower (p a:Pair) (t j:ℕ) (pos:0<value p):compare (scale (j+1) p) (scale (2^t) a)=true ↔
    (j:ℝ)+1≤2^t*(value a/value p):=by
  rw [compared,value_scale,value_scale];push_cast;rw [mul_div_assoc',le_div_iff₀ pos]
theorem upper (p a:Pair) (t j:ℕ) (pos:0<value p):compare (scale (2^t) a) (scale j p)=true ↔
    2^t*(value a/value p)≤j:=by
  rw [compared,value_scale,value_scale];push_cast;rw [mul_div_assoc',div_le_iff₀ pos]
theorem zeros (p a:Pair) (t j:ℕ) (pos:0<value p):cell p a t j=.zero ↔ (j:ℝ)+1≤2^t*(value a/value p):=by
  classical
  unfold cell;simp only [lower _ _ _ _ pos,upper _ _ _ _ pos];split_ifs <;>simp_all
theorem ones (p a:Pair) (t j:ℕ) (pos:0<value p):cell p a t j=.one ↔ 2^t*(value a/value p)≤j:=by
  classical
  unfold cell;simp only [lower _ _ _ _ pos,upper _ _ _ _ pos];split_ifs <;>simp_all;linarith
theorem more (p a:Pair) (t j:ℕ) (pos:0<value p):cell p a t j=.more ↔
    (j:ℝ)<2^t*(value a/value p) ∧ 2^t*(value a/value p)<j+1:=by
  classical
  unfold cell;simp only [lower _ _ _ _ pos,upper _ _ _ _ pos];split_ifs <;>simp_all
theorem unique (p a:Pair) (t:ℕ) (pos:0<value p) (x y:ℕ)
    (hx:cell p a t x=.more) (hy:cell p a t y=.more):x=y:=by
  obtain ⟨lx,ux⟩:=(more _ _ _ _ pos).mp hx;obtain ⟨ly,uy⟩:=(more _ _ _ _ pos).mp hy
  have X:x<y+1:=by exact_mod_cast lx.trans uy
  have Y:y<x+1:=by exact_mod_cast ly.trans ux
  omega
theorem tail (p a:Pair) (t:ℕ) (pos:0<value p):
    ((Finset.range (2^t)).filter (fun j=>cell p a t j=.more)).card≤1:=by
  rw [Finset.card_le_one];intro x hx y hy
  exact unique p a t pos x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
#print axioms unique
#print axioms tail
end Paper7.QuantumDyadic
