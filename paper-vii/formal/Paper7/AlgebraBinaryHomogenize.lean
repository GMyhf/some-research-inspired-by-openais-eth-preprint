import Paper7.AlgebraBinarySharing
import Paper7.AlgebraAffineProjection

/-! Actual bounded-cost shared binary-gate homogenization with arbitrary
free affine leaves, followed by any affine projection, even one that lowers
degree. All coefficients are taken before specialization. -/

namespace Paper7.BalancedFactors

open BinarySharing SharedCircuit Finset MvPolynomial EuclideanCuts
open scoped BigOperators

variable {G H K : Type} [Field K]

private noncomputable def coords (s : G → Poly H K) (d : ℕ) {n : ℕ} (p : Program (Node (AffineLeaf G K)) n) :
    Fin n × Fin (d+1) → Poly H K := fun a =>
  eval₂Hom C s (homogeneousComponent a.2.val (p.run (Node.value Subtype.val) a.1))

private theorem ref_component (s : G → Poly H K) (hs : ∀i,(s i).totalDegree≤1) (d : ℕ) {n : ℕ}
    (p : Program (Node (AffineLeaf G K)) n) (r : Ref (AffineLeaf G K) n) (k : Fin (d+1)) :
    Reach (coords s d p) (eval₂Hom C s (homogeneousComponent k.val (r.value Subtype.val (p.run (Node.value Subtype.val))))) := by
  cases r with
  | gate i => exact Or.inl ⟨(i,k),rfl⟩
  | leaf a => exact Or.inr ((affine_component s hs a.val k.val).trans a.property)

private theorem gate_component (s : G → Poly H K) (hs : ∀i,(s i).totalDegree≤1) (d : ℕ) {n : ℕ}
    (p : Program (Node (AffineLeaf G K)) n) (g : Node (AffineLeaf G K) n) (k : Fin (d+1)) :
    Extends (coords s d p) (fun _:Unit => coords s d (p.push g) (0,k)) (2*(d+1)) := by
  obtain ⟨op,a,b⟩ := g
  let v := p.run (Node.value Subtype.val)
  let A := a.value Subtype.val v
  let B := b.value Subtype.val v
  let π := eval₂Hom (C : K →+* Poly H K) s
  let ac := fun j => π (homogeneousComponent j A)
  let bc := fun j => π (homogeneousComponent j B)
  have ha (j : Fin (d+1)) : Reach (coords s d p) (ac j.val) := ref_component s hs _ p a j
  have hb (j : Fin (d+1)) : Reach (coords s d p) (bc j.val) := ref_component s hs _ p b j
  change Extends _ (fun _:Unit => π (homogeneousComponent k.val (op.value A B))) _
  cases op with
  | add =>
    simp only [Binary.value,map_add]
    exact relax (operation .add (ha k) (hb k)) (by omega)
  | sub =>
    simp only [Binary.value,map_sub]
    exact relax (operation .sub (ha k) (hb k)) (by omega)
  | mul =>
    let L (j : Fin (k.val+1)) : Fin (d+1) := ⟨j.val,by omega⟩
    let R (j : Fin (k.val+1)) : Fin (d+1) := ⟨k.val-j.val,by omega⟩
    have hsum : π (homogeneousComponent k.val (A*B))=
        ∑j : Fin (k.val+1),ac (L j).val*bc (R j).val := by
      rw [product_component,map_sum]
      simp only [map_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => ac i*bc j)]
      exact (Fin.sum_univ_eq_sum_range (fun i => ac i*bc (k.val-i)) _).symm
    change Extends _ (fun _:Unit => π (homogeneousComponent k.val (A*B))) _
    rw [hsum]
    apply relax (BinarySharing.sum _ _ _ (fun _ => 1) fun j => operation .mul (ha (L j)) (hb (R j)))
    simp; omega

/-- The witnesses simultaneously hold all degree layers of all previous
registers. An occurrence of a shared predecessor is an ordinary wire. -/
theorem homogeneous_registers (s : G → Poly H K) (hs : ∀i,(s i).totalDegree≤1)
    (d : ℕ) {n : ℕ} (p : Program (Node (AffineLeaf G K)) n) :
    Known (coords s d p) (2*n*(d+1)^2) := by
  induction p with
  | empty =>
    exact ⟨0,by omega,.empty,fun j => j.1.elim0,fun j => j.1.elim0⟩
  | @push n p g ih =>
    let x := coords s d p
    let y (j : Fin (d+1)) := coords s d (p.push g) (0,j)
    have start : Known (Sum.elim x x) (2*n*(d+1)^2) :=
      select ih (fun j => by cases j with | inl a => exact Or.inl ⟨a,rfl⟩ | inr a => exact Or.inl ⟨a,rfl⟩)
    have layer := bundle (x:=x) (d+1) y (fun _ => 2*(d+1)) (fun j => gate_component s hs d p g j)
    have all := layer _ _ x start
    have he : (2*n*(d+1)^2+∑ _j:Fin (d+1),2*(d+1))=2*(n+1)*(d+1)^2 := by simp; ring
    rw [he] at all
    apply select all
    rintro ⟨i,j⟩
    refine Fin.cases (Or.inl ⟨.inr j,rfl⟩) (fun b => Or.inl ⟨.inl (b,j),rfl⟩) i

/-- Every degree-component border circuit transports to its affine
restriction after exact homogeneous extraction. Costs are binary arithmetic
gates, and both the original and new inputs are unrestricted free affine forms. -/
theorem homogeneous_border [Finite G] (s : G → Poly H K) (hs : ∀i,(s i).totalDegree≤1)
    (d k c : ℕ) (T : Exponents G d → K) (ht : Border (binaryOutputs G K d c) T) :
    Border (binaryOutputs H K k (2*c*(d+1)^2)) (transfer s d k T) := by
  apply border_transfer s d k _ _ T _ ht
  rintro _ ⟨m,hm,p,out,rfl⟩
  let A := out.value Subtype.val (p.run (Node.value Subtype.val))
  let B := eval₂Hom (C : K →+* Poly H K) s (homogeneousComponent d A)
  have hr := ref_component s hs d p out (⟨d,by omega⟩ : Fin (d+1))
  have h : Known (fun _:Unit => B) (2*m*(d+1)^2) := select (homogeneous_registers s hs d p) (fun _ => hr)
  obtain ⟨t,ht,q,r,hq⟩ := h
  refine ⟨t,ht.trans (by gcongr),q,r (),?_⟩
  change coefficients k (eval₂Hom C s (fromCoefficients d (coefficients d A)))=_
  rw [recover_component]
  exact congrArg (coefficients k) (hq ()).symm

#print axioms homogeneous_registers
#print axioms homogeneous_border

end Paper7.BalancedFactors
