import Paper7.LowerNewtonFactorialSupport

/-! Reconstruct the specified multi-output program from precisely the jointly
acquired retained-node evaluations. The triangular expansion used by the
solver is derived from the word-gate promise on the original cell. -/

namespace Paper7.LowerNewton.FactorialSupport

open Paper7.FinitePrecision Paper7.DenseNewton Paper7.LowerNewton.Enumeration
open scoped BigOperators
variable {r m p : ℕ} {last : Fin r → ℕ}

def kept (last : Fin r → ℕ) (p : ℕ) : Fin (rows last p).length ≃ {k : ClosedBox last // retained p k} :=
  (equivalence _ (order last p)).trans (Equiv.subtypeEquivRight fun k => membership last p k)

theorem kernel_value (x k : ClosedBox last) :
    binomWeight p x k = ∏ i, ((x i).val.choose (k i).val : Word p) := by
  simp [binomWeight,binomial]

theorem expansion (F : ClosedBox last → Fin m → Word p) (hF : CoordinateGates p F)
    (x : ClosedBox last) (j : Fin m) :
    F x j=∑ i : Fin (rows last p).length, binomWeight p x (rows last p)[i]*column F (rows last p)[i] j := by
  classical
  let weight (k : ClosedBox last) := binomWeight p x k*column F k j
  have reconstruct : (∑ k,weight k) = F x j := by
    simpa [weight] using congrFun (column_reconstruction F x) j
  have outside : ∑ k : {k : ClosedBox last // ¬retained p k}, weight k.val = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [weight,column_zero_unretained hF k.prop]
  have split := Fintype.sum_subtype_add_sum_subtype (retained p) weight
  rw [outside,add_zero] at split
  rw [←reconstruct,←split]
  exact ((kept last p).sum_comp (fun k => weight k.val)).symm

def sample (F : ClosedBox last → Fin m → Word p) := table (rows last p) (fun x => Vector.ofFn (F x))

theorem columns (F : ClosedBox last → Fin m → Word p) (hF : CoordinateGates p F)
    (i : Fin (rows last p).length) (j : Fin m) :
    (sample F).output[i][j] = column F (rows last p)[i] j := by
  let xs := rows last p
  let c (k : ℕ) (t : Fin m) := if h:k<xs.length then column F xs[k] t else 0
  have got := table_value xs (order last p) (fun x => Vector.ofFn (F x)) c
  have equation (a : Fin xs.length) (t : Fin m) : (Vector.ofFn (F xs[a]))[t] =
      ∑ v : Fin xs.length, (∏ h, ((xs[a] h).val.choose (xs[v] h).val : Word p))*c v.val t := by
    have eq := expansion F hF xs[a] t
    simpa [xs,c,kernel_value] using eq
  simpa [sample,c,xs] using got equation i j

theorem costs (F : ClosedBox last → Fin m → Word p) :
    let xs := rows last p
    (sample F).acquisitions=xs.length ∧ (sample F).pascalAdditions=(height xs)^2 ∧
      (sample F).substitutionOps = xs.length.choose 2*(r+2*m) :=
  table_cost (rows last p) (fun x => Vector.ofFn (F x))

theorem calls (last : Fin r → ℕ) (p : ℕ) :
    (rows last p).length = Fintype.card {k : ClosedBox last // retained p k} := by
  simpa using Fintype.card_congr (kept last p)

end Paper7.LowerNewton.FactorialSupport
#print axioms Paper7.LowerNewton.FactorialSupport.columns
#print axioms Paper7.LowerNewton.FactorialSupport.costs
#print axioms Paper7.LowerNewton.FactorialSupport.calls
