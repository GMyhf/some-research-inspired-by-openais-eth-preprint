import Paper7.MainSuppliedQuotient
import Paper7.MainVisitBound

/-! Insert scalar marks between one jointly acquired vector of local summands
and one original coefficient readout. Each local product has a shared wire. -/
namespace Paper7.MainMarkedReuse
open TreeDescent FiniteArithmetic HomogeneousCompilation MainScalar
open scoped BigOperators

variable {R S I V Y : Type} [CommRing R] [CommRing S] [Fintype V]
variable {K : V→Type} [∀ v,Fintype (K v)]

theorem collect_map {N : Type} [Fintype N] (φ : R→+*S) (f : N→Expr R I) (x : I→S) (r : N) :
    (collect f).evalMap φ x r=(f r).evalMap φ x := by
  simp [collect,Circuit.evalMap,Wire.evalMap,expr_compile]

noncomputable def marks (w : ∀ v,K v→Wire R I) : Circuit R I V :=
  collect fun v => finiteProd (fun i => Expr.atom (w v i))

noncomputable def scale (d : ℕ) : Circuit R ((V×Fin d)⊕V) (V×Fin d) :=
  collect fun t => Expr.binary .mul (.atom (.inl (.inr t.1))) (.atom (.inl (.inl t)))

noncomputable def insert (d : ℕ) (get : Circuit R I (V×Fin d)) (w : ∀ v,K v→Wire R I) :=
  Circuit.seq (Circuit.par get (marks w)) (scale d)

theorem insert_value (φ : R→+*S) (d : ℕ) (get : Circuit R I (V×Fin d)) (w : ∀ v,K v→Wire R I)
    (x : I→S) (v : V) (j : Fin d) :
    (insert d get w).evalMap φ x (v,j)=(∏ i,(w v i).evalMap φ x)*get.evalMap φ x (v,j) := by
  change (scale d).evalMap φ (Sum.elim (get.evalMap φ x) ((marks w).evalMap φ x)) (v,j)=_
  rw [scale,collect_map]
  change (marks w).evalMap φ x v*_=_
  rw [marks,collect_map,MainScalar.finiteProd_map]
  rfl

theorem insert_cost (d : ℕ) (get : Circuit R I (V×Fin d)) (w : ∀ v,K v→Wire R I) :
    (insert d get w).gates=get.gates+(∑v,Fintype.card (K v))+Fintype.card V*d := by
  simp [insert,marks,scale,collect_ops,Circuit.gates,finiteProd_ops,Expr.ops,Fintype.card_prod]

noncomputable def marked (d : ℕ) (get : Circuit R I (V×Fin d)) (w : ∀ v,K v→Wire R I)
    (finish : Circuit R (V×Fin d) Y) := Circuit.seq (insert d get w) finish

theorem marked_value (φ : R→+*S) (d : ℕ) (get : Circuit R I (V×Fin d)) (w : ∀ v,K v→Wire R I)
    (finish : Circuit R (V×Fin d) Y) (x : I→S) :
    (marked d get w finish).evalMap φ x =
      finish.evalMap φ (fun t => (∏ i,(w t.1 i).evalMap φ x)*get.evalMap φ x t) := by
  apply congrArg (finish.evalMap φ)
  funext t
  exact insert_value .. 

theorem marked_bound (a J m visits : ℕ) (get : Circuit R I (V×Fin (a*J))) (w : ∀ v,K v→Wire R I)
    (finish : Circuit R (V×Fin (a*J)) Y) (size : ∀v,Fintype.card (K v)≤m) (count : Fintype.card V≤visits) :
    (marked (a*J) get w finish).gates≤get.gates+finish.gates+visits*(m+a*J) := by
  have h : (∑ v,Fintype.card (K v))≤Fintype.card V*m := calc
    _ ≤ ∑ _v : V,m := Finset.sum_le_sum (fun v _ => size v)
    _ = _ := by simp
  have b := Nat.mul_le_mul_right (m+a*J) count
  rw [Nat.mul_add] at b
  simp only [marked,Circuit.gates,insert_cost]
  omega

end Paper7.MainMarkedReuse
#print axioms Paper7.MainMarkedReuse.marked_value
#print axioms Paper7.MainMarkedReuse.marked_bound
