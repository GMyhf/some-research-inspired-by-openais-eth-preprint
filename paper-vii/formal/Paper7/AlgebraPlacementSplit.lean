import Paper7.AlgebraPlacementSum
import Paper7.AlgebraCanonicalPadic

/-! Whole color incidences on the two sides of the distinguished table.
All bit coordinates inside each half are explicitly reindexed. -/

namespace Paper7.Placement

open CanonicalLift Filtered
open scoped BigOperators Matrix

structure Split (I A : Type*) (w h : ℕ) where
  side : I ≃ Bool×A
  index : A×Fin w ≃ Fin h×Bool

variable {I A : Type*} {w h : ℕ}

def Split.layout (c : Split I A w h) : I×Fin w ≃ Bool×(Fin h×Bool) :=
  ((c.side.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans ((Equiv.refl Bool).prodCongr c.index)

def weight (h : ℕ) (p : Fin h×Bool) := if p.2 then q h*2^p.1.val else 0

def Split.weights (c : Split I A w h) (p : I×Fin w) := weight h (c.layout p).2

def Split.combine (c : Split I A w h) (x y : A×Fin w→Bool) (p : I×Fin w) : Bool :=
  if (c.side p.1).1 then y ((c.side p.1).2,p.2) else x ((c.side p.1).2,p.2)

def bitAt (z : Side h) (p : Fin h×Bool) := if p.2 then (z p.1).2 else (z p.1).1

def Split.read (c : Split I A w h) (x : A×Fin w→Bool) : Side h := fun i =>
  (x (c.index.symm (i,false)),x (c.index.symm (i,true)))

def Split.set (c : Split I A w h) (z : Side h) (p : A×Fin w) := bitAt z (c.index p)

@[simp] theorem Split.read_set (c : Split I A w h) (z : Side h) : c.read (c.set z)=z := by
  funext i; simp [read,set,bitAt]

private theorem split_bit (c : Split I A w h) (x : A×Fin w→Bool) (p : A×Fin w) :
    bitAt (c.read x) (c.index p)=x p := by
  let z := c.index p
  have hz : c.index.symm z=p := c.index.symm_apply_apply _
  change bitAt (c.read x) z=x p
  rw [←hz]; rcases z with ⟨i,t⟩; cases t <;> rfl

private theorem side_product (h : ℕ) (z : Side h) :
    (∏p : Fin h×Bool,unary (weight h p) (bitAt z p))=∏i,unaryPair h i.val (z i) := by
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl; intro i _
  rw [Fintype.prod_bool]; rcases he : z i with ⟨x,y⟩
  cases x <;> cases y <;> simp [unary,weight,bitAt,he,unaryPair,a] <;> ring

theorem split_value [Fintype I] (c : Split I A w h) (b : ℕ) (x y : A×Fin w→Bool) :
    2^b*value h c.weights (c.combine x y)=raw h b (c.read x) (c.read y) := by
  let F (p : Bool×(Fin h×Bool)) := unary (weight h p.2) (bitAt (if p.1 then c.read y else c.read x) p.2)
  have hh (p : I×Fin w) : unary (c.weights p) (c.combine x y p)=F (c.layout p) := by
    change unary _ (if (c.side p.1).1 then y _ else x _)=
      unary _ (bitAt (if (c.side p.1).1 then c.read y else c.read x) (c.index ((c.side p.1).2,p.2)))
    cases ht : (c.side p.1).1 <;> simp [split_bit,Split.weights]
  unfold value raw
  congr 2
  simp_rw [hh]
  rw [Equiv.prod_comp c.layout F,Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [F,if_true,Bool.false_eq_true,if_false,side_product,products]
  exact mul_comm _ _

def Split.table [Fintype I] (c : Split I A w h) (R : Type*) [Semiring R] (b : ℕ) :
    Matrix (A×Fin w→Bool) (A×Fin w→Bool) R :=
  fun x y => (2^b*value h c.weights (c.combine x y):ℕ)

theorem selected_table [Fintype I] (c : Split I A w h) (R : Type*) [CommRing R] (b : ℕ) :
    (c.table R b).submatrix (fun i => c.set (selected h i)) (fun j => c.set (selected h j))=
      selectedMatrix R h b := by
  ext i j; change ((2^b*value h c.weights _:ℕ):R)=_
  rw [split_value,Split.read_set,Split.read_set]; rfl

private theorem raw_creation_cast (h b : ℕ) (u v : Side h) :
    (raw h b u v:ZMod (2^creation h b))=((2^b*products h u v:ℕ):ZMod (2^creation h b)) := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
  have he := (Nat.mod_modEq (products h u v) (2^(4*h+1))).mul_left' (2^b)
  simpa only [raw,←pow_add,creation,Nat.add_assoc] using he

theorem creation_factor [Fintype I] (c : Split I A w h) (b : ℕ) :
    Factors (c.table (ZMod (2^creation h b)) b) 1 := by
  let side (x : A×Fin w→Bool) : ℕ := ∏i,unaryPair h i.val (c.read x i)
  refine ⟨fun x _ => ((2^b*side x:ℕ):ZMod (2^creation h b)),fun _ y => (side y:ZMod (2^creation h b)),?_⟩
  ext x y
  change ((2^b*value h c.weights _:ℕ):ZMod (2^creation h b))=_
  rw [split_value,raw_creation_cast,Matrix.mul_apply,Fin.sum_univ_one]
  simp only [products,side,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem sub_factors {R X Y T : Type*} [CommRing R] {M : Matrix X Y R} {k : ℕ}
    (hf : Factors M k) (x : T→X) (y : T→Y) : Factors (M.submatrix x y) k := by
  obtain ⟨L,B,rfl⟩ := hf
  exact ⟨fun i => L (x i),fun i j => B i (y j),rfl⟩

theorem source_jump [Fintype I] (c : Split I A w h) (b p : ℕ) (hp : creation h b<p) :
    Factors (c.table (ZMod (2^creation h b)) b) 1 ∧
    ∀k, Factors (c.table (ZMod (2^p)) b) k → q h≤k := by
  refine ⟨creation_factor c b,?_⟩
  intro k hf
  have hr := sub_factors hf (fun i => c.set (selected h i)) (fun j => c.set (selected h j))
  rw [selected_table] at hr
  simpa [width,hp] using (binary_rank h b p (by omega)).2 hr

#print axioms split_value
#print axioms selected_table
#print axioms creation_factor
#print axioms source_jump

end Paper7.Placement
