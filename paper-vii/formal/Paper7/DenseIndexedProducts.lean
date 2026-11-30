import Paper7.DenseIndexedCache
import Paper7.DenseDirectDivisionFile

/-! The indexed evaluator shares both side caches and uses a single inverse
of the product of all vertex denominators. Every arithmetic loop carries
its direct-access word-operation count. -/
noncomputable section
namespace Paper7.DenseIndexed
open DenseMarginalFile ProductContraction FinitePrecision
open scoped BigOperators

def prod_ {r : ℕ} {I : Type} (rows : List I) (read : I→Paid (Word r)) : Paid (Word r) :=
  sweep (fun h k=>let x:=read k; ⟨h*x.val,x.ops+1⟩) rows ⟨1,1⟩

theorem prod_val {r : ℕ} {I : Type} (rows : List I) (read : I→Paid (Word r)) :
    (prod_ rows read).val=(rows.map (fun k=>(read k).val)).prod := by
  rw [prod_,sweep_val]
  have h (t : Word r) : rows.foldl (fun y k=>y*(read k).val) t=t*(rows.map (fun k=>(read k).val)).prod := by
    induction rows generalizing t with
    | nil=>simp
    | cons k ks ih=>rw [List.foldl_cons,ih,List.map_cons,List.prod_cons,mul_assoc]
  exact (h 1).trans (one_mul _)

theorem prod_cost {r : ℕ} {I : Type} (rows : List I) (read : I→Paid (Word r)) :
    (prod_ rows read).ops=1+(rows.map (fun k=>(read k).ops+1)).sum := by
  unfold prod_;exact sweep_cost _ _ (by intros;rfl) _ _

def power_ {r : ℕ} (w : Word r) (k : ℕ) := prod_ (List.range k) (fun _=>⟨w,0⟩)
theorem power_val {r : ℕ} (w : Word r) (k : ℕ) : (power_ w k).val=w^k := by simp [power_,prod_val]
theorem power_cost {r : ℕ} (w : Word r) (k : ℕ) : (power_ w k).ops=1+k := by simp [power_,prod_cost]

def denominator_ {e q r : ℕ} (S : Side e q r) (full : (v : Fin S.vertices)→Word r) :=
  prod_ (List.finRange S.vertices) (fun v=>power_ (full v) (S.arity v-1))

theorem denom_val {e q r : ℕ} (S : Side e q r) : (denominator_ S (tau S)).val=((sideDen S.owner S.tables : ℤ) : Word r) := by
  rw [denominator_,prod_val,← List.ofFn_eq_map,Fin.prod_ofFn]
  simp only [sideDen,Int.cast_prod,Int.cast_pow,power_val,cached_total]
  apply Finset.prod_congr rfl;intro v _;congr 1
  rw [Fintype.card_congr (S.coord v),Fintype.card_fin]

def dot_ {q r : ℕ} (left right : Fin q→Word r) : Paid (Word r) :=
  sweep (fun t a=>⟨t+left a*right a,4⟩) (List.finRange q) ⟨0,1⟩

theorem dot_val {q r : ℕ} (u v : Fin q→Word r) : (dot_ u v).val=∑a,u a*v a := by
  rw [dot_,sweep_val]
  rw [←show (addRows (List.finRange q) (fun a=>u a*v a)).val=(List.finRange q).foldl (fun h a=>h+u a*v a) 0 from sweep_val ..]
  rw [added,← List.ofFn_eq_map,Fin.sum_ofFn]
theorem dot_cost {q r : ℕ} (u v : Fin q→Word r) : (dot_ u v).ops=1+q*4 := by
  unfold dot_;rw [sweep_cost _ (fun _=>4) (by intros;rfl)];simp

def numerator_ (G : Graph) (l h : Fin G.edges→Fin G.colors→Word G.width) :=
  prod_ (List.finRange G.edges) (fun j=>dot_ (l j) (h j))
theorem num_val (G : Graph) : (numerator_ G (portWord G.left) (portWord G.right)).val=(G.U : Word G.width) := by
  rw [numerator_,prod_val,← List.ofFn_eq_map,Fin.prod_ofFn]
  simp only [dot_val,cached_marginal,Graph.U,numerator,Int.cast_sum,Int.cast_mul,Int.cast_prod]

def inv_ {r : ℕ} (v : Word r) : ℕ→Paid (Word r)
  | 0=>⟨1,1⟩
  | k+1=>let t:=inv_ v k; ⟨t.val*(2-v*t.val),t.ops+3⟩

theorem inv_val (v : ℤ) (r k : ℕ) : (inv_ (v:Word r) k).val=(Newton.iter v k : Word r) := by
  induction k with
  | zero=>simp [inv_,Newton.iter]
  | succ k ih=>simp only [inv_,Newton.iter,ih,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
theorem inv_cost {r : ℕ} (v : Word r) (k : ℕ) : (inv_ v k).ops=1+3*k := by induction k with
  | zero=>rfl
  | succ k ih=>simp only [inv_,ih];omega

end Paper7.DenseIndexed
#print axioms Paper7.DenseIndexed.denom_val
#print axioms Paper7.DenseIndexed.num_val
#print axioms Paper7.DenseIndexed.inv_val
