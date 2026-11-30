import Paper7.NormalBarrierFieldProtocol

/-! Deterministic information bound with arbitrary nonseparable public
weights and full e-bit answers. A short, actual adaptive zero path
admits a nonzero indistinguishable table with at most eQ+1 entries. -/

namespace Paper7.NormalBarrier.FieldProbe
open scoped BigOperators

variable {I K:Type*} [Fintype I] [DecidableEq I] [Fintype K] [Field K] [CharP K 2]

def extendTable (B:Finset I) (a:B→ZMod 2) (i:I) := if h:i∈B then a ⟨i,h⟩ else 0

def support (a:I→ZMod 2) := Finset.univ.filter (fun i => a i≠0)

theorem sparse_collision (q:List (I→K)) (e:ℕ) (size:Fintype.card K=2^e) (short:e*q.length<Fintype.card I) :
    ∃c:I→ZMod 2,(∃x,c x≠0) ∧ (support c).card≤e*q.length+1 ∧ ∀g∈q,linearRead g c=0 := by
  classical
  obtain ⟨B,_,card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ:Finset I)) (n := e*q.length+1) (by simpa using short)
  let rows (a:B→ZMod 2) (j:Fin q.length) := linearRead q[j.val] (extendTable B a)
  have less : Fintype.card (Fin q.length→K)<Fintype.card (B→ZMod 2) := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,ZMod.card,size,card,←pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have collision : ¬Function.Injective rows := fun hi => (not_lt_of_ge (Fintype.card_le_of_injective _ hi)) less
  obtain ⟨a,b,eq,ne⟩ := Function.not_injective_iff.mp collision
  let c := extendTable B a-extendTable B b
  refine ⟨c,?_,?_,?_⟩
  · by_contra! no
    apply ne
    funext x
    exact sub_eq_zero.mp (by simpa [c,extendTable,x.property] using no x.val)
  · apply (Finset.card_le_card (show support c⊆B from fun i hi => by
      by_contra bad
      exact (Finset.mem_filter.mp hi).2 (by simp [c,extendTable,bad]))).trans_eq card
  · intro g hg
    obtain ⟨j,hj,h⟩ := List.getElem_of_mem hg
    exact (by rw [←h]; exact (map_sub (linearRead q[j]) _ _).trans (sub_eq_zero.mpr (congrFun eq ⟨j,hj⟩)))

def denseRead (g:I→K) (a:I→ZMod 2) := linearRead g a

theorem deterministic_dense (e:ℕ) (size:Fintype.card K=2^e) (P:Adaptive.Algorithm (I→K) K)
    (zero:Adaptive.evaluate denseRead (0:I→ZMod 2) P=false)
    (correct:∀a:I→ZMod 2,(∃i,a i≠0)→Adaptive.evaluate denseRead a P=true) :
    Fintype.card I≤e*(Adaptive.path denseRead (0:I→ZMod 2) P).length := by
  by_contra! short
  obtain ⟨c,hit,_,hidden⟩ := sparse_collision (Adaptive.path denseRead (0:I→ZMod 2) P) e size short
  have agree := Adaptive.same denseRead P (0:I→ZMod 2) c (fun q h => (map_zero (linearRead q)).trans (hidden q h).symm)
  rw [zero,correct c hit] at agree
  contradiction

end Paper7.NormalBarrier.FieldProbe

#print axioms Paper7.NormalBarrier.FieldProbe.sparse_collision
#print axioms Paper7.NormalBarrier.FieldProbe.deterministic_dense
