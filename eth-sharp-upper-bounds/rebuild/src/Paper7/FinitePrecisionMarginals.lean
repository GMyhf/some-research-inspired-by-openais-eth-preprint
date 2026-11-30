import Paper7.FinitePrecisionWord
import Mathlib.Logic.Equiv.Sum

/-! The raw numerator and denominator of the product-table contraction.
Tables have one actual port per incident edge. The cleared marginal
identity holds over every commutative semiring, including word rings. -/

namespace Paper7.ProductContraction

open scoped BigOperators

variable {J A R : Type} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] [CommSemiring R]

def total (T : (J→A)→R) := ∑ x,T x

def marginal (T : (J→A)→R) (i : J) (a : A) := ∑ x,if x i=a then T x else 0

def ProductTable (T : (J→A)→R) := ∃ c:R,∃ f : J→A→R,∀x,T x=c*∏i,f i (x i)

omit [DecidableEq A] in
theorem total_product (c : R) (f : J→A→R) :
    total (fun x=>c*∏i,f i (x i))=c*∏i,∑a,f i a := by
  unfold total;rw [←Finset.mul_sum,Fintype.prod_sum]

theorem marginal_product (c : R) (f : J→A→R) (i : J) (a : A) :
    marginal (fun x=>c*∏j,f j (x j)) i a =
      c*f i a*∏j,if j=i then 1 else ∑z,f j z := by
  classical
  let pin (j : J) (z : A) : R := if j=i then (if z=a then 1 else 0) else 1
  let g (j : J) (z : A) := f j z*pin j z
  have ht (x : J→A) : (if x i=a then c*∏j,f j (x j) else 0)=c*∏j,g j (x j) := by
    simp only [g,Finset.prod_mul_distrib,pin,Finset.prod_ite_eq',Finset.mem_univ,if_true]
    split_ifs <;> simp
  have hs (j : J) : (∑z,g j z)=(if j=i then f i a else 1)*(if j=i then 1 else ∑z,f j z) := by
    by_cases hj : j=i
    · subst j;simp [g,pin,mul_ite]
    · simp [g,pin,hj]
  unfold marginal
  simp_rw [ht]
  rw [←Finset.mul_sum,←Fintype.prod_sum]
  simp only [hs,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true,mul_assoc]

private theorem other_products (u : J→R) :
    (∏ i : J,∏ j : J, if j=i then 1 else u j)=(∏ j,u j)^(Fintype.card J-1) := by
  classical
  rw [Finset.prod_comm,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have he : (∏ i ∈ Finset.univ.erase j,if j=i then 1 else u j)=∏ _i ∈ Finset.univ.erase j,u j :=
    Finset.prod_congr rfl (fun i hi=>if_neg (Ne.symm (Finset.mem_erase.mp hi).1))
  rw [he,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ]
  simp

/-- Marginal reconstruction in its denominator-cleared form. -/
theorem table_identity (T : (J→A)→R) (hp : ProductTable T) (hd : 0<Fintype.card J) (x : J→A) :
    (∏ i,marginal T i (x i))=(total T)^(Fintype.card J-1)*T x := by
  obtain ⟨c,f,h⟩ := hp
  rw [show T=(fun x=>c*∏i,f i (x i)) from funext h]
  simp only [marginal_product,total_product,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    other_products,mul_pow]
  rw [show c^(Fintype.card J)=c^(Fintype.card J-1)*c by
    rw [←pow_succ,Nat.sub_add_cancel hd]]
  ring

variable {E L U : Type} [Fintype E] [Fintype L] [Fintype U] [DecidableEq L] [DecidableEq U]
variable (l : E→L) (u : E→U)

abbrev Ports {V : Type} (k : E→V) (v : V) := {i : E // k i=v}
abbrev Tables {V : Type} (k : E→V) (A R : Type) := (v : V)→(Ports k v→A)→R

variable [DecidableEq E]

def sideValue {V : Type} [Fintype V] (k : E→V) (T : Tables k A R) (x : E→A) :=
  ∏v,T v (fun e=>x e)

def partition (T : Tables l A R) (W : Tables u A R) := ∑x,sideValue l T x*sideValue u W x

def portMarginal {V : Type} [DecidableEq V] (k : E→V) (T : Tables k A R) (i : E) (a : A) :=
  marginal (T (k i)) ⟨i,rfl⟩ a

def numerator (T : Tables l A R) (W : Tables u A R) :=
  ∏i,∑a,portMarginal l T i a*portMarginal u W i a

def sideDen {V : Type} [Fintype V] [DecidableEq V] (k : E→V) (T : Tables k A R) :=
  ∏v,(total (T v))^(Fintype.card (Ports k v)-1)

def denominator (T : Tables l A R) (W : Tables u A R) := sideDen l T*sideDen u W

private theorem port_product {V : Type} [Fintype V] [DecidableEq V] (k : E→V)
    (T : Tables k A R) (x : E→A) :
    (∏i,portMarginal k T i (x i))=∏v,∏ e : Ports k v,marginal (T v) e (x e) := by
  calc
    _ = ∏ p : (v : V) × Ports k v,portMarginal k T p.2 (x p.2) :=
      ((Equiv.sigmaFiberEquiv k).prod_comp (fun i=>portMarginal k T i (x i))).symm
    _ = _ := by
      rw [Fintype.prod_sigma]
      apply Finset.prod_congr rfl
      intro v _
      apply Finset.prod_congr rfl
      rintro ⟨i,rfl⟩ _
      rfl

private theorem side_identity {V : Type} [Fintype V] [DecidableEq V] (k : E→V) (T : Tables k A R)
    (hp : ∀v,ProductTable (T v)) (hd : ∀v,0<Fintype.card (Ports k v)) (x : E→A) :
    (∏i,portMarginal k T i (x i))=sideDen k T*sideValue k T x := by
  rw [port_product]
  simp only [table_identity _ (hp _) (hd _),Finset.prod_mul_distrib]
  rfl

theorem marginal_contraction (T : Tables l A R) (W : Tables u A R)
    (hT : ∀v,ProductTable (T v)) (hW : ∀v,ProductTable (W v))
    (hl : ∀v,0<Fintype.card (Ports l v)) (hu : ∀v,0<Fintype.card (Ports u v)) :
    numerator l u T W=denominator l u T W*partition l u T W := by
  unfold numerator partition denominator
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib,side_identity l T hT hl,side_identity u W hW hu]
  ring

#print axioms table_identity
#print axioms marginal_contraction

end Paper7.ProductContraction
