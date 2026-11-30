import Paper7.NativeValueMenuCodec
import Paper7.CircuitOracleCompactLex

/-! Lexicographic comparison of the flat canonical Boolean witnesses
is exactly ordinary lexicographic comparison of the original dense
exponent tuples, in their printed coordinate order. -/
noncomputable section
namespace Paper7.NativeValueOracle.ChoiceGrid
open CircuitLanguages.Relativized
variable {α:Type} (G:Grid α)
def Earlier {N:ℕ} (x y:Fin N→ℕ): Prop := ∃ i, x i < y i ∧ ∀ r, r < i → x r = y r

theorem place_lt {R C:ℕ} {i j:Fin R} {s t:Fin C} (lt:i<j):finProdFinEquiv (i,s)<finProdFinEquiv (j,t):=by
  change s.val+C*i.val<t.val+C*j.val
  have step:=Nat.mul_le_mul_left C (show i.val+1≤j.val from lt);rw [Nat.mul_succ] at step
  have small:=s.isLt;omega

theorem place_row {R C:ℕ} (i:Fin R) (s t:Fin C):finProdFinEquiv (i,s)<finProdFinEquiv (i,t) ↔ s<t:=by
  change s.val+C*i.val<t.val+C*i.val ↔ s.val<t.val;omega

theorem lookup (a:α) (x:Fin (G.rows a)→ℕ) (i:Fin (G.rows a)) (t:Fin (G.cols a)):
    write G a x (finProdFinEquiv (i,t))=decide (t.val<x i):=by
  unfold write;rw [Equiv.symm_apply_apply]

theorem lex (a:α) (x y:Fin (G.rows a)→ℕ) (hx:∀i,x i≤G.cols a) (hy:∀i,y i≤G.cols a):
    CompactWords.Lex (write G a x) (write G a y)↔Earlier x y:=by
  constructor
  · rintro ⟨idx,lo,hi,prior⟩
    obtain ⟨⟨i,k⟩,rfl⟩:=finProdFinEquiv.surjective idx
    rw [lookup] at lo hi
    have small:=of_decide_eq_false lo;have large:=of_decide_eq_true hi
    refine ⟨i,by omega,?_⟩
    intro r lt
    have agree (t:Fin (G.cols a)):decide (t.val<x r)=decide (t.val<y r):=by
      rw [←lookup G a x r t,←lookup G a y r t];exact prior _ (place_lt lt)
    by_contra h
    rcases lt_or_gt_of_ne h with h|h
    · let j:Fin (G.cols a):=⟨x r,h.trans_le (hy r)⟩
      have same:=agree j
      change decide (x r<x r)=decide (x r<y r) at same
      rw [decide_eq_false (Nat.lt_irrefl _),decide_eq_true h] at same;contradiction
    · let j:Fin (G.cols a):=⟨y r,h.trans_le (hx r)⟩
      have same:=agree j
      change decide (y r<x r)=decide (y r<y r) at same
      rw [decide_eq_true h,decide_eq_false (Nat.lt_irrefl _)] at same;contradiction
  · rintro ⟨i,h,prior⟩
    let k:Fin (G.cols a):=⟨x i,h.trans_le (hy i)⟩
    refine ⟨finProdFinEquiv (i,k),?_,?_,?_⟩
    · rw [lookup];exact decide_eq_false (Nat.lt_irrefl _)
    · rw [lookup];exact decide_eq_true h
    · intro idx lt;obtain ⟨⟨r,j⟩,rfl⟩:=finProdFinEquiv.surjective idx
      rw [lookup,lookup]
      rcases lt_trichotomy r i with earlier|eq_|late
      · rw [prior r earlier]
      · subst r;have below: j.val<x i:=(place_row i j k).mp lt
        rw [decide_eq_true below,decide_eq_true (below.trans h)]
      · exact False.elim ((not_lt_of_ge lt.le) (place_lt late))

end Paper7.NativeValueOracle.ChoiceGrid
#print axioms Paper7.NativeValueOracle.ChoiceGrid.lex
