import Paper7.WilliamsIKWFieldTape

noncomputable section
namespace Paper7.WilliamsIKW.Design
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open scoped BigOperators
theorem fixed_sum {α:Type} {s:α→Files.Word} (k:ℕ) (f:Fin k→α→ℕ)
    (each:∀i,N s (f i)):N s (fun x=>∑i:Fin k,f i x):=by
  induction k with
  | zero=>simpa only [Finset.univ_eq_empty,Finset.sum_empty] using const s 0
  | succ k ih=>
    apply (plus (each 0) (ih (fun i=>f i.succ) (fun i=>each i.succ))).congr
    intro x;dsimp only;rw [Fin.sum_univ_succ (f:=fun i=>f i x)]
def rowN (s k i j:ℕ):ℕ:=(∑a:Fin k,(i/s^a.val%s)*j^a.val)%s
theorem row_value (s k:ℕ) [Fact s.Prime] (i:Fin (s^k)) (j:Fin m):
    (row s k i j).val=rowN s k i.val j.val:=by
  let w:=∑a:Fin k,(i.val/s^a.val%s)*j.val^a.val
  have eq_:row s k i j=(w:ZMod s):=by
    unfold row polynomial w;rw [Polynomial.eval_finset_sum,Nat.cast_sum];apply Finset.sum_congr rfl
    intro a _;simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,Nat.cast_mul,Nat.cast_pow];rfl
  rw [eq_];exact ZMod.val_natCast .. 
theorem row_file {α:Type} {src:α→Files.Word} (s i j:α→ℕ) (k:ℕ)
    (pos:∀x,0<s x) (q:N src s) (rank:N src i) (j_:N src j):N src (fun x=>rowN (s x) k (i x) (j x)):=by
  apply rem_ _ q pos;apply fixed_sum;intro a
  exact mul (rem_ (quot rank (timesPower a.val q) (fun x=>pow_pos (pos x) _)) q pos) (timesPower a.val j_)
end Paper7.WilliamsIKW.Design
#print axioms Paper7.WilliamsIKW.Design.row_file
