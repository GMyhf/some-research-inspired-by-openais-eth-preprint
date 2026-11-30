import Paper7.MatchingCNF
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! The weighted count of the actual matching clauses is the ordinary
matrix permanent, not a separately postulated matching polynomial. -/

namespace Paper7.PermanentEncoding

open MatchingPermutation
open scoped BigOperators

variable {N : ℕ}

abbrev Edge (G : Fin N → Fin N → Bool) := {e : Fin N×Fin N // G e.1 e.2=true}

def src (G : Fin N → Fin N → Bool) (e : Edge G) : Fin N := e.val.1
def dst (G : Fin N → Fin N → Bool) (e : Edge G) : Fin N := e.val.2

theorem simple (G : Fin N → Fin N → Bool) :
    Function.Injective (fun e => (src G e,dst G e)) := by
  intro a b h
  exact Subtype.ext h

theorem allowed_iff (G : Fin N → Fin N → Bool) (f : Equiv.Perm (Fin N)) :
    Allowed (src G) (dst G) f ↔ ∀ v, G v (f v)=true := by
  constructor
  · intro h v
    obtain ⟨e,he⟩ := h v
    have hp := e.property
    change G (src G e) (dst G e)=true at hp
    rwa [he.1,he.2] at hp
  · intro h v
    exact ⟨⟨(v,f v),h v⟩,rfl,rfl⟩

noncomputable instance allowedFintype (G : Fin N → Fin N → Bool) :
    Fintype {f : Equiv.Perm (Fin N) // ∀ v, G v (f v)=true} := Fintype.ofFinite _

noncomputable def matchingEquiv (G : Fin N → Fin N → Bool) :
    {z : Edge G → Bool // Cover (src G) (dst G) z} ≃
      {f : Equiv.Perm (Fin N) // ∀ v, G v (f v)=true} :=
  (coverEquiv (src G) (dst G) (simple G)).trans
    (Equiv.subtypeEquivRight (allowed_iff G))

variable {R : Type*} [CommSemiring R]

theorem cover_sum (G : Fin N → Fin N → Bool) (X : Fin N×Fin N → R) :
    (∑ z : {z : Edge G → Bool // Cover (src G) (dst G) z},
      ∏ e, if z.val e then X e.val else 1)=
    ∑ f : {f : Equiv.Perm (Fin N) // ∀ v, G v (f v)=true}, ∏ v, X (v,f.val v) := by
  classical
  apply Fintype.sum_equiv (matchingEquiv G)
  intro z
  rw [selection_weight (src G) (dst G) z.val z.property (fun e => X e.val)]
  apply Finset.prod_congr rfl
  intro v _
  have hs := chosen_spec (src G) (dst G) z.val z.property v
  change X ((src G (chosen (src G) (dst G) z.val z.property v)),
    dst G (chosen (src G) (dst G) z.val z.property v)) =
      X (v,dst G (chosen (src G) (dst G) z.val z.property v))
  rw [hs.1]

def matrix (G : Fin N → Fin N → Bool) (X : Fin N×Fin N → R) : Matrix (Fin N) (Fin N) R :=
  fun i j => if G i j then X (i,j) else 0

theorem permanent_sum (G : Fin N → Fin N → Bool) (X : Fin N×Fin N → R) :
    (matrix G X).permanent=
      ∑ f : {f : Equiv.Perm (Fin N) // ∀ v, G v (f v)=true}, ∏ v, X (v,f.val v) := by
  classical
  rw [← Matrix.permanent_transpose,Matrix.permanent]
  simp only [Matrix.transpose_apply,matrix]
  calc
    _=∑ f∈(Finset.univ.filter (fun f : Equiv.Perm (Fin N) => ∀ v, G v (f v)=true)),
        ∏ v, if G v (f v) then X (v,f v) else 0 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro f _ hf
      have hn : ¬∀ v, G v (f v)=true := by simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hf
      obtain ⟨v,hv⟩ := not_forall.mp hn
      apply Finset.prod_eq_zero (Finset.mem_univ v)
      simp [hv]
    _=∑ f : {f : Equiv.Perm (Fin N) // ∀ v, G v (f v)=true},
        ∏ v, if G v (f.val v) then X (v,f.val v) else 0 :=
      Finset.sum_subtype (p:=fun f : Equiv.Perm (Fin N) => ∀ v, G v (f v)=true)
      (Finset.univ.filter (fun f : Equiv.Perm (Fin N) => ∀ v, G v (f v)=true))
      (by simp) (fun f => ∏ v, if G v (f v) then X (v,f v) else 0)
    _=_ := by
      apply Finset.sum_congr rfl
      intro f _
      apply Finset.prod_congr rfl
      intro v _
      simp [f.property v]

/-- The entire scalar-weight identity, hence its specialization to
independent polynomial indeterminates, is valid over every commutative semiring. -/
theorem cnf_permanent (G : Fin N → Fin N → Bool)
    (out incoming : Fin N → List (Edge G))
    (hout : ∀ v e, e∈out v ↔ src G e=v)
    (hin : ∀ v e, e∈incoming v ↔ dst G e=v)
    (X : Fin N×Fin N → R) :
    (∑ y : {y : CNFCloning.Clone (MatchingCNF.formula out incoming) → Bool //
        DefinitionalCNF.Holds (CNFCloning.encode (MatchingCNF.formula out incoming)) y},
      ∏ e, if y.val (CNFCloning.root (MatchingCNF.formula out incoming) e) then X e.val else 1)=
      (matrix G X).permanent := by
  rw [MatchingCNF.weighted (src G) (dst G) out incoming hout hin (fun e => X e.val),
    cover_sum,permanent_sum]

#print axioms matchingEquiv
#print axioms cover_sum
#print axioms permanent_sum
#print axioms cnf_permanent

end Paper7.PermanentEncoding
