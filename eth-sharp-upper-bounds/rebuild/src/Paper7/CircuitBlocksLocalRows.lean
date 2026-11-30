import Paper7.QuadraticVerifierSelectedCount
import Paper7.QuadraticVerifierRankAffine

/-! Original block semantics at a physical port assignment. Each
selected gate contributes its own consistency equality. Every emitted
register is separately pinned to a public bit or port, including the
final acceptance pin. A supplied affine leaf chart is applied before
the actual partial DAG evaluation. -/

namespace Paper7.CircuitBlocks.Local
open SharedCircuit TruthCNF QuadraticVerifier QuadraticVerifier.Selected
open QuadraticVerifier.SelectedIndex QuadraticVerifier.SelectedInterpolation QuadraticVerifier.RankReduction

structure Block (w p n d : ℕ) where
  table : Program (Gate (Fin w⊕Fin p)) n
  emit : Fin d→Fin n
  target : Fin d→Bool⊕Fin p

def want (B : Block w p n d) (a : Fin p→Bool) (i : Fin d) : Bool := Sum.elim id a (B.target i)

def inputs (a : Fin p→Bool) (x : X w) : Fin w⊕Fin p→Bool := Sum.elim (fun j => bitEquiv.symm (x j)) a

def Accept (B : Block w p n d) (a : Fin p→Bool) (x : X w) : Prop :=
  ∀i,B.table.run (Gate.value (inputs a x)) (B.emit i)=want B a i

def values (c : Fin n→Bool) : X (k+count c) ≃ X k×(Sel c→Bool) :=
  (assignment c).symm.trans (Equiv.prodCongr (Equiv.piCongrRight (fun _ => bitEquiv)) (Equiv.refl _))

def positions (c : Fin n→Bool) (d : ℕ) : (Sel c ⊕ Fin d)≃Fin (count c+d) :=
  (Equiv.sumCongr (index c) (Equiv.refl _)).trans finSumFinEquiv

def residual (B : Block w p n d) (a : Fin p→Bool) (c : Fin n→Bool) (x : X w) (z : Sel c→Bool) :
    (Sel c ⊕ Fin d)→F
  | .inl j => GateRows.bit (z j)+GateRows.bit (expected B.table (inputs a x) (evaluate B.table c (inputs a x) z) j.val)
  | .inr i => GateRows.bit (evaluate B.table c (inputs a x) z (B.emit i))+GateRows.bit (want B a i)

theorem residual_zero (B : Block w p n d) (a : Fin p→Bool) (c : Fin n→Bool) (x : X w) (z : Sel c→Bool) :
    (∀i,residual B a c x z i=0) ↔ Consistent B.table c (inputs a x) z ∧ Accept B a x := by
  have bits (b q : Bool) : GateRows.bit b+GateRows.bit q=0 ↔ b=q := by cases b <;> cases q <;> decide
  simp only [Sum.forall,residual,bits]
  change (_∧_) ↔ Consistent B.table c (inputs a x) z ∧ _
  constructor
  · rintro ⟨ok,pins⟩
    exact ⟨ok,by simpa only [consistent_run B.table c _ _ ok] using pins⟩
  · rintro ⟨ok,pins⟩
    exact ⟨ok,by simpa only [consistent_run B.table c _ _ ok] using pins⟩

def equation (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool)
    (j : Fin (count c+d)) (y : X (k+count c)) : F :=
  let z := values c y
  residual B a c (chart z.1) z.2 ((positions c d).symm j)

def Quadratic (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool) : Prop :=
  ∀j,∃q : Poly (k+count c),∀y,equation B a chart c j y=q.eval y

def rows (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool) :=
  List.ofFn (fun j => sample (equation B a chart c j))

theorem row_zero (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool)
    (valid : Quadratic B a chart c) (y : X (k+count c)) :
    Holds (rows B a chart c) y ↔
      Consistent B.table c (inputs a (chart (values c y).1)) (values c y).2 ∧ Accept B a (chart (values c y).1) := by
  rw [←residual_zero]
  constructor
  · intro H j
    let t := positions c d j
    have mem := H _ (List.mem_ofFn.mpr ⟨t,rfl⟩)
    have val := reconstruct _ (valid t) y
    rw [val] at mem
    simpa only [equation,t,Equiv.symm_apply_apply] using mem
  · intro H q mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    exact (reconstruct _ (valid j) y).trans (H _)

def leafEquiv (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool)
    (valid : Quadratic B a chart c) :
    ↥(zeroSet (rows B a chart c)) ≃ {u : X k // Accept B a (chart u)} where
  toFun y := ⟨(values c y.val).1,((row_zero B a chart c valid _).mp ((mem_zeroSet ..).mp y.property)).2⟩
  invFun u :=
    let x := inputs a (chart u.val)
    let z := fun i : Sel c => B.table.run (Gate.value x) i.val
    ⟨(values c).symm (u.val,z),(mem_zeroSet ..).mpr ((row_zero B a chart c valid _).mpr (by
      rw [Equiv.apply_symm_apply]
      exact ⟨(consistent_iff B.table c x z).mpr rfl,u.property⟩))⟩
  left_inv y := by
    apply Subtype.ext
    apply (values c).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rfl
    · exact ((consistent_iff B.table c _ _).mp ((row_zero B a chart c valid _).mp ((mem_zeroSet ..).mp y.property)).1).symm
  right_inv u := Subtype.ext (congrArg Prod.fst ((values c).apply_symm_apply _))

def leaf (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool) :=
  reduce (k+count c) (rows B a chart c)

theorem leaf_exact (B : Block w p n d) (a : Fin p→Bool) (chart : X k→ᵃ[F] X w) (c : Fin n→Bool)
    (valid : Quadratic B a chart c) :
    (leaf B a chart c).streamValue=(Nat.card {u : X k // Accept B a (chart u)}:ℤ) ∧
    (leaf B a chart c).masks≤2^(count c+d) ∧
    (leaf B a chart c).innerCells≤(leaf B a chart c).masks*(12*(k+count c+1)^3) := by
  have eq := Nat.card_congr (leafEquiv B a chart c valid)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at eq
  exact ⟨(stream_correct _).trans (congrArg (fun z : ℕ => (z:ℤ)) eq),
    by simpa only [leaf,rows,List.length_ofFn] using (leaf B a chart c).mask_le,
    (leaf B a chart c).inner_bound⟩

end Paper7.CircuitBlocks.Local
#print axioms Paper7.CircuitBlocks.Local.leafEquiv
#print axioms Paper7.CircuitBlocks.Local.leaf_exact
