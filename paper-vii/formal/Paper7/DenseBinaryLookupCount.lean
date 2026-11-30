import Paper7.DenseBinaryLookupCNF

/-! Parsimonious ordinary 3-CNF for the dyadic alphabet, with a
uniform gate, literal-occurrence and primary-bit bound that has no
maximum-degree multiplier. -/
noncomputable section
namespace Paper7.DenseBinaryLookup
open BooleanExpressions FiniteThreshold SharedCircuit DefinitionalCNF
open scoped BigOperators
variable {m n w h : ℕ} (d : Fin n → ℕ) (port : (v : Fin n) → Fin (d v) → Fin m)
variable (X : (v : Fin n) → (Fin (d v) → Fin (2^w)) → ℕ)

def weight := ∑ α : Fin m → Fin (2^w), ∏ v, X v (fun i => α (port v i))

abbrev Witness := (x : Colors m w) × ((v : Fin n) → {u : Fin h → Bool // number u < localValue d port X v x})

def fibers (fit : ∀ v row, X v row < 2^h) :
    {x : Input m n w h → Bool // (predicate d port X).eval x = true} ≃ Witness (h:=h) d port X where
  toFun x := ⟨x.val ∘ Sum.inl,fun v => ⟨fun j => x.val (.inr (v,j)), (predicate_correct d port X fit x.val).mp x.property v⟩⟩
  invFun x := ⟨Sum.elim x.1 (fun z => (x.2 z.1).val z.2),
    (predicate_correct d port X fit _).mpr (fun v => (x.2 v).property)⟩
  left_inv x := by apply Subtype.ext; funext j; cases j <;> rfl
  right_inv x := by cases x; rfl

theorem count (fit : ∀ v row, X v row < 2^h) :
    Nat.card {x : Input m n w h → Bool // (predicate d port X).eval x = true} = weight d port X := by
  classical
  rw [Nat.card_congr (fibers d port X fit),Nat.card_eq_fintype_card]
  simp only [Witness,Fintype.card_sigma,Fintype.card_pi]
  let f := fun α : Fin m → Fin (2^w) => ∏ v, X v (fun i => α (port v i))
  change _ = ∑ α, f α
  rw [← (colors (m:=m) (w:=w)).sum_comp f]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.prod_congr rfl
  intro v _
  rw [← Nat.card_eq_fintype_card]
  exact threshold_count h (localValue d port X v x) (fit v _).le

def entries (w : ℕ) := ∑ v : Fin n, (2^w)^(d v)

theorem vertices_le : n ≤ entries d w := by
  calc n = ∑ _v : Fin n, 1 := by simp
       _ ≤ ∑ v : Fin n, (2^w)^(d v) := Finset.sum_le_sum (fun _ _ => Nat.pow_pos (Nat.two_pow_pos _))

theorem cost (bits : 0 < h) : (predicate (h:=h) d port X).charge ≤ 36*h*entries d w+1 := by
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun (v : Fin n) _ =>
    (Nat.le_add_right (localTest (h:=h) d port X v).charge 10).trans (local_charge (h:=h) d port X v))
  rw [← Finset.mul_sum] at all
  change (∑ v, (localTest (h:=h) d port X v).charge) ≤ (23*h+11)*entries d w at all
  have sub : 23*h+11+2 ≤ 36*h := by omega
  have le := Nat.mul_le_mul_right (entries d w) sub
  have vertices := vertices_le (w:=w) d
  simp only [predicate,all_charge,List.map_ofFn,List.sum_ofFn,List.length_ofFn,Function.comp_apply]
  nlinarith

theorem formula (bits : 0 < h) (fit : ∀ v row, X v row < 2^h) :
    ∃ (k : ℕ) (p : Program (BoolGate (Input m n w h)) k) (out : Fin k),
      (∀ c ∈ withOutput p out, c.length ≤ 3) ∧
      Fintype.card (Input m n w h) + k + (withOutput p out).length + ((withOutput p out).map List.length).sum ≤
        520*(h*entries d w + w*m + 1) ∧
      Nat.card {x : Input m n w h ⊕ Fin k → Bool // Holds (withOutput p out) x} = weight d port X := by
  obtain ⟨k,p,out,fee,correct⟩ := expression_circuit (predicate (h:=h) d port X)
  obtain ⟨clauses,width⟩ := output_size p out
  refine ⟨k,p,out,width,?_,?_⟩
  · have gates := fee.le.trans (cost d port X bits)
    have uses := ColorCNF.literal_length_bound _ width
    have hs := Nat.mul_le_mul_right h (vertices_le (w:=w) d)
    simp only [Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    nlinarith
  · rw [parsimonious_count]
    have eq_ : {x : Input m n w h → Bool // p.run (BoolGate.interpret x) out = true} =
        {x : Input m n w h → Bool // (predicate d port X).eval x = true} := by
      congr 1; funext x; rw [correct]
    rw [eq_]
    exact count d port X fit

end Paper7.DenseBinaryLookup
#print axioms Paper7.DenseBinaryLookup.formula
