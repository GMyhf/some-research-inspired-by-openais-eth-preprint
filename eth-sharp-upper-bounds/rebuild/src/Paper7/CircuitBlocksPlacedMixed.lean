import Paper7.CircuitBlocksContraction
import Paper7.QuadraticVerifierSelectedSamples

/-! Each local integer tensor entry is evaluated by the mixed affine/
quadratic solver on the real compiled block and on every named output.
Their resulting integer contraction counts the original circuit. -/

namespace Paper7.CircuitBlocks.Placed.Placement
open SharedCircuit TruthCNF QuadraticVerifier QuadraticVerifier.SelectedIndex Local
open scoped BigOperators
variable {I B : Type} [DecidableEq B] (P : Placement I B n)

abbrev Pin (out : Fin n) (b : B) :=
  {j : Fin n // P.gateOwner j=b ∧ P.exportGate j=true} ⊕ {_u : Unit // P.gateOwner out=b}

structure Indices (out : Fin n) (b : B) where
  w : ℕ
  p : ℕ
  d : ℕ
  priv : P.Priv b≃Fin w
  port : P.Port≃Fin p
  pins : P.Pin out b≃Fin d

def indexed (p : Program (Gate I) n) (out : Fin n) (b : B) (E : P.Indices out b) :
    Local.Block E.w E.p n E.d where
  table := SelectedSamples.renameProgram (Sum.map E.priv E.port) (P.localTable b p id)
  emit i := match E.pins.symm i with
    | .inl j => j.val
    | .inr _ => out
  target i := match E.pins.symm i with
    | .inl j => .inr (E.port (.inr ⟨j.val,j.property.2⟩))
    | .inr _ => .inl true

def coords {out : Fin n} {b : B} (E : P.Indices out b) : X E.w≃(P.Priv b→Bool) :=
  Equiv.arrowCongr E.priv.symm bitEquiv.symm

theorem indexed_run (p : Program (Gate I) n) (out : Fin n) (b : B) (E : P.Indices out b)
    (a : P.Port→Bool) (x : X E.w) : (P.indexed p out b E).table.run
    (Gate.value (Local.inputs (a ∘ E.port.symm) x))=P.run p b a (P.coords E x) := by
  have env : Local.inputs (a ∘ E.port.symm) x ∘ Sum.map E.priv E.port=Sum.elim (P.coords E x) a := by
    funext s
    cases s with
    | inl i => rfl
    | inr i => simp [Function.comp_def,Local.inputs]
  rw [indexed,SelectedSamples.renameProgram_value,env]
  rfl

theorem indexed_accept (p : Program (Gate I) n) (out : Fin n) (b : B) (E : P.Indices out b)
    (a : P.Port→Bool) (x : X E.w) :
    Local.Accept (P.indexed p out b E) (a ∘ E.port.symm) x ↔ P.Patch p out a b (P.coords E x) := by
  unfold Local.Accept
  rw [P.indexed_run p out b E a x]
  constructor
  · intro all
    constructor
    · intro j own pub
      simpa [indexed,Local.want] using all (E.pins (.inl ⟨j,own,pub⟩))
    · intro own
      simpa [indexed,Local.want] using all (E.pins (.inr ⟨(),own⟩))
  · rintro ⟨ports,final⟩ i
    obtain ⟨pin,rfl⟩ := E.pins.surjective i
    cases pin with
    | inl j => simpa [indexed,Local.want] using ports j.val j.property.1 j.property.2
    | inr u => simpa [indexed,Local.want] using final u.property

theorem mixed_entry (p : Program (Gate I) n) (out : Fin n) (b : B) (E : P.Indices out b)
    (a : P.Port→Bool) (tree : Tree n E.w)
    (valid : Valid (P.indexed p out b E) (a ∘ E.port.symm) tree (AffineMap.id F (X E.w))) :
    (mixed (P.indexed p out b E) (a ∘ E.port.symm) tree).result=(P.entry p out a b:ℤ) := by
  rw [Local.original_entry _ _ _ valid]
  exact congrArg (fun u:ℕ => (u:ℤ)) (Nat.card_congr
    (Equiv.subtypeEquiv (P.coords E) (P.indexed_accept p out b E a)))

theorem mixed_contraction [Fintype I] [DecidableEq I] [Fintype B] (p : Program (Gate I) n)
    (out : Fin n) (legal : P.Legal p) (E : (b:B)→P.Indices out b)
    (trees : (a:P.Port→Bool)→(b:B)→Tree n (E b).w)
    (valid : ∀a b,Valid (P.indexed p out b (E b)) (a ∘ (E b).port.symm)
        (trees a b) (AffineMap.id F (X (E b).w))) :
    (∑a:P.Port→Bool,∏b,(mixed (P.indexed p out b (E b))
      (a ∘ (E b).port.symm) (trees a b)).result)=
      (Nat.card {x : I→Bool // p.run (Gate.value x) out=true}:ℤ) := by
  simp_rw [P.mixed_entry p out _ _ _ _ (valid _ _)]
  exact_mod_cast P.contraction p out legal

end Paper7.CircuitBlocks.Placed.Placement
#print axioms Paper7.CircuitBlocks.Placed.Placement.mixed_contraction
