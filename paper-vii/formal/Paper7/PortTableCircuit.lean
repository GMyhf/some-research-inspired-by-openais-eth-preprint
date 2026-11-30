import Paper7.PortExpansion
import Paper7.MainScalarJets

/-! Actual scalar gates for bounded local endpoint tables. An entry is
an arithmetic expression in declared inputs; it is never a free oracle. -/

namespace Paper7.PortTableCircuit

open PortPolynomial TreeDescent FiniteArithmetic HomogeneousCompilation
open scoped BigOperators Classical

variable {E V I R S : Type} [Fintype E] [Fintype V] [CommRing R] [CommRing S]

noncomputable def localExpr (owner : E → V) (v : V)
    (entry : (Port owner v → Bool) → Expr R I) (basis : E → Bool → Expr R I) : Expr R I :=
  finiteSum (fun b => .binary .mul (entry b)
    (finiteProd (fun p : Port owner v => basis p.val (b p))))

noncomputable def sideExpr (owner : E → V)
    (entry : ∀ v,(Port owner v → Bool) → Expr R I) (basis : E → Bool → Expr R I) : Expr R I :=
  finiteProd (fun v => localExpr owner v (entry v) basis)

omit [Fintype V] in
theorem local_value (f : R →+* S) (x : I → S) (owner : E → V) (v : V)
    (entry : (Port owner v → Bool) → Expr R I) (basis : E → Bool → Expr R I) :
    (localExpr owner v entry basis).evalMap f x=
      PortExpansion.localFactor owner v (fun b => (entry b).evalMap f x)
        (fun e b => (basis e b).evalMap f x) := by
  simp only [localExpr,MainScalar.finiteSum_map,Expr.evalMap,Op.eval,
    MainScalar.finiteProd_map,PortExpansion.localFactor]

theorem side_value (f : R →+* S) (x : I → S) (owner : E → V)
    (entry : ∀ v,(Port owner v → Bool) → Expr R I) (basis : E → Bool → Expr R I) :
    (sideExpr owner entry basis).evalMap f x=
      PortExpansion.side owner (fun v b => (entry v b).evalMap f x)
        (fun e b => (basis e b).evalMap f x) := by
  simp only [sideExpr,MainScalar.finiteProd_map,local_value,PortExpansion.side]

omit [Fintype V] in
theorem local_cost (owner : E → V) (v : V)
    (entry : (Port owner v → Bool) → Expr R I) (basis : E → Bool → Expr R I)
    (a b : ℕ) (he : ∀ x,(entry x).ops≤a) (hb : ∀ e x,(basis e x).ops≤b) :
    (localExpr owner v entry basis).ops≤
      2^Fintype.card (Port owner v)*(Fintype.card (Port owner v)*(b+1)+a+2) := by
  rw [localExpr,finiteSum_ops]
  have h (x : Port owner v → Bool) :
      (Expr.binary Op.mul (entry x)
        (finiteProd (fun p : Port owner v => basis p.val (x p)))).ops≤
        a+Fintype.card (Port owner v)*(b+1)+1 := by
    simp only [Expr.ops,finiteProd_ops]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun p (_ : p∈(Finset.univ : Finset (Port owner v))) => hb p.val (x p))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have hx := he x
    nlinarith
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x (_ : x∈(Finset.univ : Finset (Port owner v → Bool))) => h x)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_bool] at hh ⊢
  nlinarith

theorem side_cost (owner : E → V)
    (entry : ∀ v,(Port owner v → Bool) → Expr R I) (basis : E → Bool → Expr R I)
    (d a b : ℕ) (hd : ∀ v,Fintype.card (Port owner v)≤d)
    (he : ∀ v x,(entry v x).ops≤a) (hb : ∀ e x,(basis e x).ops≤b) :
    (sideExpr owner entry basis).ops≤Fintype.card V*(2^d*(d*(b+1)+a+2)+1) := by
  rw [sideExpr,finiteProd_ops]
  have h (v : V) : (localExpr owner v (entry v) basis).ops≤2^d*(d*(b+1)+a+2) :=
    (local_cost owner v (entry v) basis a b (he v) hb).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hd v))
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right (b+1) (hd v)) a) 2))
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun v (_ : v∈(Finset.univ : Finset V)) => h v)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  nlinarith

#print axioms local_value
#print axioms side_value
#print axioms local_cost
#print axioms side_cost

end Paper7.PortTableCircuit
