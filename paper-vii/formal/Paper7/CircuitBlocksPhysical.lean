import Paper7.CircuitBlocksCopies
import Paper7.CircuitBlocksPlacedMixed

/-! The original accepting count through physical equality edges and
local mixed solvers, plus the support-only root precision for SAT. -/

namespace Paper7.CircuitBlocks.Placed.Placement
open SharedCircuit TruthCNF QuadraticVerifier Local
open scoped BigOperators
variable {I B : Type} [DecidableEq B] [Fintype B] [Fintype I] [DecidableEq I] (P : Placement I B n)

def attach (C : Copies P.Port) := (b:B)→(s:P.Port)→Fin (C.extra s+1)

theorem physical_mixed (p : Program (Gate I) n) (out : Fin n) (legal : P.Legal p)
    (C : Copies P.Port) (atWire : P.attach C) (E : (b:B)→P.Indices out b)
    (trees : (a:P.Port→Bool)→(b:B)→Tree n (E b).w)
    (valid : ∀a b,Valid (P.indexed p out b (E b)) (a ∘ (E b).port.symm)
        (trees a b) (AffineMap.id F (X (E b).w))) :
    (∑v:C.Wire→Bool,if C.equalityBits v then ∏b,(mixed (P.indexed p out b (E b))
        (C.read atWire b v ∘ (E b).port.symm) (trees (C.read atWire b v) b)).result else 0)=
        (Nat.card {x : I→Bool // p.run (Gate.value x) out=true}:ℤ) := by
  exact (C.physical_sum atWire (fun b a => (mixed (P.indexed p out b (E b))
    (a ∘ (E b).port.symm) (trees a b)).result)).trans (P.mixed_contraction p out legal E trees valid)

noncomputable def supportRoot (p : Program (Gate I) n) (out : Fin n)
    (C : Copies P.Port) (atWire : P.attach C) :=
  ∑v:C.Wire→Bool,if C.equalityBits v then ∏b,P.support p out (C.read atWire b v) b else 0

theorem root_bound (p : Program (Gate I) n) (out : Fin n) (C : Copies P.Port) (atWire : P.attach C) :
    P.supportRoot p out C atWire≤2^Fintype.card C.Wire := by
  rw [supportRoot,C.physical_sum atWire (fun b a => P.support p out a b)]
  refine (P.support_bound p out).trans (Nat.pow_le_pow_right (by decide) ?_)
  exact Fintype.card_le_of_injective (fun s:P.Port => (⟨s,0⟩:C.Wire))
    (fun _ _ eq => congrArg Sigma.fst eq)

theorem root_precision (p : Program (Gate I) n) (out : Fin n) (C : Copies P.Port) (atWire : P.attach C) :
    P.supportRoot p out C atWire % 2^(Fintype.card C.Wire+1)=P.supportRoot p out C atWire := by
  apply Nat.mod_eq_of_lt
  have pow := Nat.two_pow_pos (Fintype.card C.Wire)
  have le := P.root_bound p out C atWire
  rw [pow_succ]
  omega

theorem support_positive (p : Program (Gate I) n) (out : Fin n) (legal : P.Legal p)
    (C : Copies P.Port) (atWire : P.attach C) :
    0<P.supportRoot p out C atWire ↔ ∃x : I→Bool,p.run (Gate.value x) out=true := by
  classical
  rw [supportRoot,C.physical_sum atWire (fun b a => P.support p out a b),P.support_count,Finset.card_pos]
  constructor
  · rintro ⟨a,ha⟩
    have good := (Finset.mem_filter.mp ha).2
    let chosen (b : B) : {x : P.Priv b→Bool // P.Patch p out a b x} :=
      Classical.choice (Nat.card_pos_iff.mp (good b)).1
    exact ⟨P.inputs a (fun b => (chosen b).val),(P.glued p out legal a _ (fun b => (chosen b).property)).2⟩
  · rintro ⟨x,hit⟩
    refine ⟨P.canonical p x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun b => ?_⟩⟩
    exact Nat.card_pos_iff.mpr ⟨⟨⟨_,P.canonical_patch p out legal x hit b⟩⟩,inferInstance⟩

end Paper7.CircuitBlocks.Placed.Placement
#print axioms Paper7.CircuitBlocks.Placed.Placement.physical_mixed
#print axioms Paper7.CircuitBlocks.Placed.Placement.root_precision
#print axioms Paper7.CircuitBlocks.Placed.Placement.support_positive
