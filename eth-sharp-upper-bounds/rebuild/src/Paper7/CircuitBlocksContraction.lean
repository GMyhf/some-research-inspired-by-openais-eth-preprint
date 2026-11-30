import Paper7.CircuitBlocksGlue
import Mathlib.Data.Fintype.BigOperators

/-! For a genuine placed DAG the product of the independently computed
integer block entries, summed over boundary assignments, equals the
original accepting input count. Support-only contraction counts the
extendible boundary strings. -/

namespace Paper7.CircuitBlocks.Placed.Placement
open SharedCircuit TruthCNF
open scoped BigOperators
variable {I B : Type} [DecidableEq B] (P : Placement I B n)

abbrev Coherent (p : Program (Gate I) n) (out : Fin n) :=
  {a : (P.Port→Bool) × P.Choices // ∀b,P.Patch p out a.1 b (a.2 b)}

omit [DecidableEq B] in
theorem restrict_inputs (a : P.Port→Bool) (x : P.Choices) : P.restrict (P.inputs a x)=x := by
  funext b i
  obtain ⟨i,hi,hb⟩ := i
  subst b
  simp [restrict,inputs,hi]

theorem port_inputs (p : Program (Gate I) n) (out : Fin n) (legal : P.Legal p)
    (a : P.Port→Bool) (x : P.Choices) (ok : ∀b,P.Patch p out a b (x b)) :
    P.canonical p (P.inputs a x)=a := by
  funext t
  cases t with
  | inl i => simp [canonical,inputs,i.property]
  | inr j =>
    have H := (P.glued p out legal a x ok).1
    exact (congrFun H j.val).symm.trans ((ok (P.gateOwner j.val)).1 j.val rfl j.property)

def originalEquiv (p : Program (Gate I) n) (out : Fin n) (legal : P.Legal p) :
    {x : I→Bool // p.run (Gate.value x) out=true} ≃ P.Coherent p out where
  toFun x := ⟨⟨P.canonical p x.val,P.restrict x.val⟩,P.canonical_patch p out legal x.val x.property⟩
  invFun e := ⟨P.inputs e.val.1 e.val.2,(P.glued p out legal _ _ e.property).2⟩
  left_inv x := Subtype.ext (P.inputs_canonical p x.val)
  right_inv e := Subtype.ext (Prod.ext (P.port_inputs p out legal _ _ e.property) (P.restrict_inputs ..))

def fibers (p : Program (Gate I) n) (out : Fin n) :
    P.Coherent p out ≃ ((a : P.Port→Bool) × ((b:B)→{x : P.Priv b→Bool // P.Patch p out a b x})) where
  toFun e := ⟨e.val.1,fun b => ⟨e.val.2 b,e.property b⟩⟩
  invFun e := ⟨(e.1,fun b => (e.2 b).val),fun b => (e.2 b).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def entry (p : Program (Gate I) n) (out : Fin n) (a : P.Port→Bool) (b : B) :=
  Nat.card {x : P.Priv b→Bool // P.Patch p out a b x}

theorem contraction [Fintype I] [DecidableEq I] [Fintype B] (p : Program (Gate I) n) (out : Fin n) (legal : P.Legal p) :
    (∑a:P.Port→Bool,∏b,P.entry p out a b)=Nat.card {x : I→Bool // p.run (Gate.value x) out=true} := by
  classical
  rw [Nat.card_congr ((P.originalEquiv p out legal).trans (P.fibers p out)),Nat.card_sigma]
  simp only [Nat.card_pi,entry]

noncomputable def support (p : Program (Gate I) n) (out : Fin n) (a : P.Port→Bool) (b : B) :=
  if 0<P.entry p out a b then 1 else 0

theorem support_count [Fintype I] [DecidableEq I] [Fintype B] (p : Program (Gate I) n) (out : Fin n) :
    (∑a:P.Port→Bool,∏b,P.support p out a b)=
      (Finset.univ.filter (fun a : P.Port→Bool => ∀b,0<P.entry p out a b)).card := by
  classical
  trans ∑a:P.Port→Bool, if ∀b,0<P.entry p out a b then 1 else 0
  swap
  · exact Finset.sum_boole (R:=ℕ) _ _
  apply Finset.sum_congr rfl
  intro a _
  by_cases ok : ∀b,0<P.entry p out a b
  · simp [support,ok]
  · obtain ⟨b,hb⟩ := not_forall.mp ok
    rw [if_neg ok,Finset.prod_eq_zero (Finset.mem_univ b)]
    simp [support,hb]

theorem support_bound [Fintype I] [DecidableEq I] [Fintype B] (p : Program (Gate I) n) (out : Fin n) :
    (∑a:P.Port→Bool,∏b,P.support p out a b)≤2^Fintype.card P.Port := by
  rw [P.support_count]
  simpa using Finset.card_le_card (Finset.filter_subset (fun a : P.Port→Bool => ∀b,0<P.entry p out a b) Finset.univ)

end Paper7.CircuitBlocks.Placed.Placement
#print axioms Paper7.CircuitBlocks.Placed.Placement.contraction
#print axioms Paper7.CircuitBlocks.Placed.Placement.support_bound
