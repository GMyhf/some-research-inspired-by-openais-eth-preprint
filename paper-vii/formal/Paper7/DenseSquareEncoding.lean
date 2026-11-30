import Paper7.DenseBinarySourceGraph
import Paper7.DenseOriginalGridRate
import Paper7.AlgebraGridInputSize

/-! Numerical entries are indexed by their original port tuples. On
the square grid, the corner alone has two independent q-colour wires,
and every input vertex has at most four. Binary expansion multiplies
the physical edge count by exactly w. -/
noncomputable section
namespace Paper7.DenseGridPrice
open BalancedFactors BalancedFactors.Square Grid EuclideanCuts ProductContraction Filter
open scoped BigOperators Topology

def corner (n : ℕ) : Checkerboard.Left n := ⟨(0,0),rfl⟩
def cornerEdge (n : ℕ) (hn : 0<n) : Bool→Edge n
  | false=>.inl (0,⟨0,hn⟩)
  | true=>.inr (⟨0,hn⟩,0)

theorem corner_arity (n : ℕ) (hn : 0<n) : 2≤Fintype.card (Ports (Checkerboard.graph n).left (corner n)) := by
  let f : Bool→Ports (Checkerboard.graph n).left (corner n) := fun b=>⟨cornerEdge n hn b,by cases b <;> rfl⟩
  have inj : Function.Injective f := by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact False.elim (Sum.noConfusion (congrArg Subtype.val h))
  simpa only [Fintype.card_bool] using Fintype.card_le_of_injective f inj

def sideLength {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (f:E→V) (q:ℕ) :=
  ∑v,q^Fintype.card (Ports f v)
def entries (n q : ℕ) := sideLength (Checkerboard.graph n).left q+sideLength (Checkerboard.graph n).right q

theorem dimensions (n w : ℕ) (hn : 0<n) :
    2^(2*w)≤entries n (2^w) ∧ entries n (2^w)≤(n+1)^2*(2^w)^4 ∧
    Fintype.card (Edge n × Fin w)=w*(2*n*(n+1)) := by
  let g:=Checkerboard.graph n
  let q:=2^w
  have positive : 0<q:=Nat.two_pow_pos _
  have lower : q^2≤sideLength g.left q :=
    (Nat.pow_le_pow_right positive (corner_arity n hn)).trans (Finset.single_le_sum (f:=fun v=>q^Fintype.card (Ports g.left v)) (fun _ _=>Nat.zero_le _) (Finset.mem_univ (corner n)))
  have sideUp {V : Type} [Fintype V] [DecidableEq V] (k : Edge n→V) (hd : ∀v,Fintype.card (Ports k v)≤4) :
      sideLength k q≤Fintype.card V*q^4 := by
    calc _≤∑_ : V,q^4:=Finset.sum_le_sum (fun v _=>Nat.pow_le_pow_right positive (hd v))
         _= _:=by simp
  have a:=Nat.add_le_add (sideUp _ Checkerboard.left_degree) (sideUp _ Checkerboard.right_degree)
  rw [←Nat.add_mul,Checkerboard.sides] at a
  refine ⟨?_,a,?_⟩
  · rw [Nat.mul_comm 2 w,pow_mul];exact lower.trans (Nat.le_add_right ..)
  · simp only [Grid.Edge,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin];ring

theorem log_grows : Tendsto (fun w : ℕ=>logDim (ordinaryColors w)) atTop atTop :=
  ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).comp grows

end Paper7.DenseGridPrice
#print axioms Paper7.DenseGridPrice.dimensions
