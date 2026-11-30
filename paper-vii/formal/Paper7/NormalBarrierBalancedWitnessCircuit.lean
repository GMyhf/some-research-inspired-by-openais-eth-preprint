import Paper7.NormalBarrierBalancedWitnessGeometry
import Paper7.NormalBarrierProductCircuit
import Paper7.TruthComposition

/-! The word list, paired quadratic, and selector are evaluated by one
finite shared Boolean program. Its inputs are in bijection with every
point used in the half-density, rank, spectrum, and affine-flat bounds. -/

noncomputable section
namespace Paper7.NormalBarrier.BalancedWitness

open QuadraticVerifier Minimax SharedCircuit TruthComposition
open scoped BigOperators Classical

def bitEquiv : Bool ≃ F where
  toFun b := if b then 1 else 0
  invFun a := decide (a=1)
  left_inv b := by cases b <;> decide
  right_inv a := by fin_cases a <;> decide

def wordField (w : ℕ) : Word w ≃ X w := Equiv.arrowCongr (Equiv.refl _) bitEquiv

def listBit (W : List (Word w)) (x : X w) : F :=
  if (wordField w).symm x ∈ W then 1 else 0

abbrev Input (w m : ℕ) := Fin w ⊕ ((Fin m × Bool) ⊕ Unit)

def coordinates (w m : ℕ) : (Input w m → Bool) ≃ Domain w m where
  toFun u := (wordField w (fun i => u (.inl i)),
    ((fun i => bitEquiv (u (.inr (.inl (i,false))))),
     (fun i => bitEquiv (u (.inr (.inl (i,true)))))),
    bitEquiv (u (.inr (.inr ()))))
  invFun z := Sum.elim ((wordField w).symm z.1)
    (Sum.elim (fun t => bitEquiv.symm (if t.2 then z.2.1.2 t.1 else z.2.1.1 t.1))
      (fun _ => bitEquiv.symm z.2.2))
  left_inv u := by
    funext t
    rcases t with i | ⟨i,b⟩ | ⟨⟩
    · simp
    · cases b <;> simp
    · simp
  right_inv z := by
    rcases z with ⟨x,⟨u,v⟩,b⟩
    simp

def variableGate (i : I) : Circuit I := ⟨1,.push .empty (.input i),0⟩

def pairChain : List (I×I) → Circuit I
  | [] => constant false
  | p::rest => combine Bool.xor (combine Bool.and (variableGate p.1) (variableGate p.2)) (pairChain rest)

theorem chain_size (pairs : List (I×I)) : (pairChain pairs).length = 4*pairs.length+1 := by
  induction pairs with
  | nil => rfl
  | cons p ps ih => simp only [pairChain,combine_length,variableGate,ih,List.length_cons]; omega

theorem chain_value (pairs : List (I×I)) (x : I → Bool) :
    bitEquiv ((pairChain pairs).eval x) =
      (pairs.map (fun t => bitEquiv (x t.1) * bitEquiv (x t.2))).sum := by
  have xor (a b : Bool) : bitEquiv (Bool.xor a b) = bitEquiv a + bitEquiv b := by
    cases a <;> cases b <;> decide
  have and (a b : Bool) : bitEquiv (Bool.and a b) = bitEquiv a * bitEquiv b := by
    cases a <;> cases b <;> decide
  induction pairs with
  | nil => rfl
  | cons p ps ih => simp only [pairChain,combine_eval,xor,and,ih,List.map_cons,List.sum_cons]; rfl

def yPairs (w m : ℕ) : List (Input w m × Input w m) :=
  List.ofFn (fun i : Fin m => (.inr (.inl (i,false)),.inr (.inl (i,true))))

def program (W : List (Word w)) (m : ℕ) : Circuit (Input w m) :=
  combine Bool.xor (variableGate (.inr (.inr ())))
    (combine Bool.xor (ofExpr (ProductCircuit.dnf Sum.inl W)) (pairChain (yPairs w m)))

theorem program_size (W : List (Word w)) (m : ℕ) :
    (program W m).length ≤ W.length*(4*w+4)+4*m+5 := by
  have dn := ProductCircuit.dnf_cost (I := Input w m) Sum.inl W
  simp only [program, combine_length, variableGate, ofExpr_length, chain_size, yPairs,
    List.length_ofFn]
  omega

theorem program_value (W : List (Word w)) (m : ℕ) (x : Input w m → Bool) :
    bitEquiv ((program W m).eval x) = value (listBit W) (coordinates w m x) := by
  have xor (a b : Bool) : bitEquiv (Bool.xor a b) = bitEquiv a + bitEquiv b := by
    cases a <;> cases b <;> decide
  have dn := ProductCircuit.dnf_value (I := Input w m) Sum.inl W x
  have table : bitEquiv ((ProductCircuit.dnf Sum.inl W).eval x) =
      listBit W (wordField w (x ∘ Sum.inl)) := by
    rw [listBit,Equiv.symm_apply_apply]
    cases e : (ProductCircuit.dnf Sum.inl W).eval x
    · rw [if_neg (fun h => Bool.noConfusion (e.symm.trans (dn.mpr h)))]; rfl
    · rw [if_pos (dn.mp e)]; rfl
  simp only [program,combine_eval,ofExpr_eval,xor,table,chain_value,yPairs,List.map_ofFn,
    Function.comp_apply, List.sum_ofFn]
  rfl

/-- All four obstructions apply simultaneously to this very circuit and
list. It remains valid when W is empty and when either coordinate block
is empty. -/
theorem simultaneous (W : List (Word w)) (m : ℕ) :
    (program W m).length ≤ W.length*(4*w+4)+4*m+5 ∧
    (∀ x, bitEquiv ((program W m).eval x) = value (listBit W) (coordinates w m x)) ∧
    Fintype.card {z : Domain w m // value (listBit W) z = 1} = 2^(w+2*m) ∧
    2^(2*m) ≤ (support (listBit W) m).card ∧
    (∀ (A : AffineSubspace F (Domain w m)), (A : Set (Domain w m)).Nonempty →
      (∀ z ∈ A, value (listBit W) z = 1) → m ≤ Module.finrank F (Domain w m ⧸ A.direction)) ∧
    (∀ (r : ℕ) (L : Domain w m →ₗ[F] X r) (g : X r → F),
      (∀ z, value (listBit W) z = g (L z)) → 2*m ≤ r) := by
  refine ⟨program_size W m,program_value W m,exact_half _ m,spectrum_lower _ m,?_,?_⟩
  · rintro A ⟨z,hz⟩ accepts
    apply affine_codimension (listBit W) A.direction z
    intro t ht
    apply accepts
    have mem := AffineSubspace.vadd_mem_of_mem_direction ht hz
    simpa only [vadd_eq_add,add_comm t z] using mem
  · intro r L g h
    simpa only [X,Module.finrank_fin_fun] using quotient_dimension (listBit W) L g h

end Paper7.NormalBarrier.BalancedWitness

#print axioms Paper7.NormalBarrier.BalancedWitness.program_value
#print axioms Paper7.NormalBarrier.BalancedWitness.simultaneous
