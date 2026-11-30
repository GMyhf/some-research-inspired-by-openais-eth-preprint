import Paper7.AlgebraGridCut
import Paper7.AlgebraGridGraph
import Paper7.AlgebraGridTree

/-! A proper bond of an actual tensor tree representing the ordinary grid
has large dimension, independently of the vertex layout or field. -/

namespace Paper7.Grid

open TreeDescent GraphTensor
open scoped BigOperators

def ends {n : ℕ} (e : Edge n) (b : Bool) : Vertex n := if b then target e else source e

abbrev VertexSlot (n Q : ℕ) (v : Vertex n) := Slot (@ends n) (fun _ => Fin Q) v
abbrev GridAssignment (n Q : ℕ) := Slots (@ends n) (fun _ => Fin Q)

noncomputable instance slotFintype (n Q : ℕ) (v : Vertex n) : Fintype (VertexSlot n Q v) := by
  classical
  unfold VertexSlot Slot
  infer_instance

theorem card_vertices (n : ℕ) : Nat.card (Vertex n)=(n+1)^2 := by
  simp [Vertex,pow_two]

/-- The leaf coding is purely local. No factorization or graph cut bound
is assumed. Width and layout may be supplied by an arbitrary actual tree. -/
theorem grid_tree_width {F : Type*} [Field F] (n Q : ℕ) (hn : 1≤n) (hQ : 0<Q)
    (t : Shape) (d : t.Tables F) (a : (Fin t.width → F) →ₗ[F] F)
    (layout : t.Leaf ≃ Vertex n) (code : ∀v, VertexSlot n Q (layout v) → Fin (t.arity v))
    (rep : ∀ z : GridAssignment n Q, a (state t d (t.pack (fun v => code v (z (layout v))))) =
      value (@ends n) (fun _ => Fin Q) F z) :
    ∃ p : Path t, p.proper ∧ Q^((n+1) ⌈/⌉ 3) ≤ p.branch.width := by
  classical
  have hnum : t.leaves=(n+1)^2 := t.card_leaves.symm.trans ((Nat.card_congr layout).trans (card_vertices n))
  have h2 : 2≤t.leaves := by rw [hnum,pow_two]; nlinarith
  obtain ⟨p,hproper,hbal⟩ := balanced_path t h2
  let c (v : Vertex n) := p.side (layout.symm v)
  have hc (v : t.Leaf) : c (layout v) = p.side v := by simp [c]
  have hb (b : Bool) : (n+1)^2 ≤ 3*Nat.card {v : Vertex n // c v=b} := by
    let eqv := layout.subtypeEquiv (p:=fun v => p.side v=b) (q:=fun v => c v=b) (fun v => by change p.side v=b ↔ c (layout v)=b; rw [hc])
    rw [← Nat.card_congr eqv,← hnum]
    exact hbal b
  have hcross := grid_balanced_cut c hb
  let lab (_ : Edge n) := Fin Q
  let Ls := Side (@ends n) lab c true
  let Rs := Side (@ends n) lab c false
  let zeroL : Ls := fun _ _ _ => ⟨0,hQ⟩
  let zeroR : Rs := fun _ _ _ => ⟨0,hQ⟩
  let g (x : Ls) (y : Rs) : t.Assignment := fun v => code v (assemble ends lab c x y (layout v))
  have hL (x : Ls) (y : Rs) (v : t.Leaf) (hy : p.side v=true) : g x y v=g x zeroR v := by
    apply congrArg (code v)
    funext e b he
    have hx : c (ends e b)=true := by rwa [he,hc]
    simp [assemble,hx]
  have hR (x : Ls) (y : Rs) (v : t.Leaf) (hy : p.side v=false) : g x y v=g zeroL y v := by
    apply congrArg (code v)
    funext e b he
    have hx : c (ends e b)=false := by rwa [he,hc]
    simp [assemble,hx]
  obtain ⟨L,B,hf⟩ := path_factor zeroL zeroR p d g (fun _ => a) hL hR
  let M := flatten ends lab F c
  let LM : Matrix Ls (Fin p.branch.width) F := L
  let BM : Matrix (Fin p.branch.width) Rs F := B
  have hM : M = LM*BM := by
    ext x y
    exact (rep (assemble ends lab c x y)).symm.trans (hf x y)
  haveI : Nonempty (Fin Q) := ⟨⟨0,hQ⟩⟩
  have hprod := flatten_rank (@ends n) lab F c
  have hcard : (n+1) ⌈/⌉ 3 ≤ Fintype.card (Across (@ends n) c) := by
    rw [← Nat.card_eq_fintype_card]
    exact hcross
  refine ⟨p,hproper,(Nat.pow_le_pow_right hQ hcard).trans ?_⟩
  change M.rank = _ at hprod
  simp only [lab,Fintype.card_fin,Finset.prod_const,Finset.card_univ] at hprod
  rw [← hprod,hM]
  exact (Matrix.rank_mul_le_left LM BM).trans (by simpa using (LM.rank_le_card_width))

#print axioms grid_tree_width

end Paper7.Grid
