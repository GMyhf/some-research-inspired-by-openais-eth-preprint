import Paper7.NormalBarrierDegree
import Paper7.NormalBarrierSingletons

/-! Exact deterministic degree-promised entry-query complexity.
A short adaptive zero path gives two distinct binary coefficient vectors
with the same transcript on its queried entries. Their difference is
an actual nonzero degree-at-most-d ANF on which the algorithm follows
the zero path. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite QueryBarrier

variable {V β:Type*} [DecidableEq V] [Fintype V]

def anfBits (c:Finset V→ZMod 2) (X:Finset V) := decide (anf c X≠0)

def degreeClass (d:ℕ) (f:Finset V→Bool) := ∃c:Finset V→ZMod 2,degreeAtMost d c ∧ f=anfBits c

noncomputable def padded (d:ℕ) (c:Row V d→ZMod 2) (X:Finset V) : ZMod 2 :=
  if h:X∈informationSet V d then c ⟨X,h⟩ else 0

theorem padded_degree (d:ℕ) (c:Row V d→ZMod 2) : degreeAtMost d (padded d c) := by
  intro A over
  simp [padded,show ¬A.card≤d by omega]

theorem padded_inj (d:ℕ) : Function.Injective (padded (V := V) d) := by
  intro a b eq
  funext A
  simpa [padded,A.property] using congrFun eq A.val

theorem repeated_output (d:ℕ) (Q:Finset (Finset V)) (short:Q.card<volume (Fintype.card V) d) :
    ∃c:Finset V→ZMod 2,degreeAtMost d c ∧ (∃x,anf c x≠0) ∧ ∀x∈Q,anf c x=0 := by
  classical
  let vals (c:Row V d→ZMod 2) (x:Q) := anf (padded d c) x
  have large : Fintype.card (Q→ZMod 2)<Fintype.card (Row V d→ZMod 2) := by
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_coe,Row,card_informationSet]
    exact Nat.pow_lt_pow_right (by decide) short
  have notInject : ¬Function.Injective vals := fun inj => (not_lt_of_ge (Fintype.card_le_of_injective _ inj)) large
  obtain ⟨a,b,eq,diff⟩ := Function.not_injective_iff.mp notInject
  let c (x:Finset V) := padded d a x-padded d b x
  have read (x:Finset V) : anf c x=anf (padded d a) x-anf (padded d b) x := Finset.sum_sub_distrib _ _
  refine ⟨c,fun A above => by simp [c,padded_degree d a A above,padded_degree d b A above],?_,?_⟩
  · by_contra! no
    apply diff
    apply padded_inj d
    funext A
    exact sub_eq_zero.mp (anf_faithful c A (fun U _ => no U))
  · intro x inQ
    exact (read x).trans (sub_eq_zero.mpr (congrFun eq ⟨x,inQ⟩))

theorem deterministic_degree_footprint (d:ℕ) (P:Protocol (Finset V) β) (zero:P.eval zeroTable=false)
    (correct:∀f,degreeClass d f→(∃D,f D=true)→P.eval f=true) :
    volume (Fintype.card V) d≤(P.footprint zeroTable).card := by
  by_contra! short
  obtain ⟨c,valid,⟨x,yes⟩,zeroQ⟩ := repeated_output d _ short
  have answer := correct (anfBits c) ⟨c,valid,rfl⟩ ⟨x,decide_eq_true yes⟩
  have same := P.eval_eq_of_agree zeroTable (anfBits c) (fun u hu => by simp [anfBits,zeroTable,zeroQ u hu])
  rw [zero,answer] at same
  contradiction

theorem degree_query_optimum (d:ℕ) (P:Protocol (Finset V) β) (priced:P.Priced 1) (zero:P.eval zeroTable=false)
    (correct:∀f,degreeClass d f→(∃D,f D=true)→P.eval f=true) :
    (volume (Fintype.card V) d:ℝ)≤P.cost zeroTable := by
  have bound := deterministic_degree_footprint d P zero correct
  apply (show (volume (Fintype.card V) d:ℝ)≤(P.footprint zeroTable).card by exact_mod_cast bound).trans
  simpa using P.footprint_price zeroTable 1 zero_le_one priced

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.repeated_output
#print axioms Paper7.NormalBarrier.degree_query_optimum
