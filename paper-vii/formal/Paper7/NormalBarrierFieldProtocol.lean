import Paper7.NormalBarrierFieldBlocks

/-! The extension-field lower bound on the original w Boolean positions,
with b=ceil(log2(e+1)), m=floor(w/b), and an explicit bijection
between these positions and the m complete blocks plus their tail.
The algorithm sees only the actual separable scalar reading. -/

namespace Paper7.NormalBarrier.FieldProbe
open scoped BigOperators
open Minimax
variable {K Ω:Type*} [Fintype K] [Field K] [DecidableEq K] [CharP K 2] [Fintype Ω]

abbrev Coords (m b r:ℕ) := (Fin m×Fin b)⊕Fin r

def coordinateOrder (w b:ℕ) : Coords (w/b) b (w%b) ≃Fin w :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans (finSumFinEquiv.trans
    (finCongr (by rw [Nat.mul_comm,Nat.div_add_mod])))

def chunk {w m b r:ℕ} (order:Coords m b r≃Fin w) : Word w ≃BlockWord (Word b) (Word r) m :=
  ((Equiv.arrowCongr order.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))

abbrev Separable (K:Type*) (w:ℕ) := Fin w→Bool→K

def root {w:ℕ} (q:Separable K w) (A:Table w) := ∑x,embed (A x)*∏i,q i (x i)

def chunkQuery {w m b r:ℕ} (order:Coords m b r≃Fin w) (q:Separable K w) : BlockQuery (Word b) (Word r) K m :=
  (fun j u => ∏i,q (order (.inl (j,i))) (u i),fun u => ∏i,q (order (.inr i)) (u i))

omit [Fintype K] [DecidableEq K] in
theorem chunk_root {w m b r:ℕ} (order:Coords m b r≃Fin w) (q:Separable K w) (A:BlockWord (Word b) (Word r) m→ZMod 2) :
    root q (A∘(chunk order))=globalRead (chunkQuery order q) A := by
  unfold root globalRead
  rw [←(chunk order).sum_comp (fun x => embed (A x)*(∏i,(chunkQuery order q).1 i (x.1 i))*(chunkQuery order q).2 x.2)]
  apply Finset.sum_congr rfl
  intro x _
  change embed (A ((chunk order) x))*(∏i,q i (x i))=
    embed (A ((chunk order) x))*(∏j,∏i,q (order (.inl (j,i))) (x (order (.inl (j,i)))))*(∏i,q (order (.inr i)) (x (order (.inr i))))
  rw [←order.prod_comp (fun i => q i (x i)),Fintype.prod_sum_type,Fintype.prod_prod_type]
  ring

def translate {Q Q' L:Type*} (f:Q→Q') : Adaptive.Algorithm Q L→Adaptive.Algorithm Q' L
  | .halt b => .halt b
  | .ask q next => .ask (f q) (fun k => translate f (next k))

theorem translation {Q Q' L X Y:Type*} (f:Q→Q') (read:Q→X→L) (read':Q'→Y→L) (x:X) (y:Y)
    (rule:∀q,read q x=read' (f q) y) (P:Adaptive.Algorithm Q L) :
    Adaptive.evaluate read' y (translate f P)=Adaptive.evaluate read x P ∧
      (Adaptive.path read' y (translate f P)).length=(Adaptive.path read x P).length := by
  induction P with
  | halt b => exact ⟨rfl,rfl⟩
  | ask q next ih =>
    simp only [translate,Adaptive.evaluate,Adaptive.path,List.length_cons,←rule]
    exact ⟨(ih _).1,congrArg Nat.succ (ih _).2⟩

theorem original_field_lower (w e:ℕ) (size:Fintype.card K=2^e) (μ:Ω→ℝ) (positive:∀ω,0≤μ ω)
    (P:Ω→Adaptive.Algorithm (Separable K w) K) (ε:ℝ)
    (zero:Adaptive.probability μ root (0:Table w) P≤ε)
    (yes:∀A:Table w,(∃x,A x≠0)→1-ε≤Adaptive.probability μ root A P) :
    (1-2*ε)/(survival e)^(w/Nat.clog 2 (e+1))≤Adaptive.expected μ root (0:Table w) P := by
  classical
  let b := Nat.clog 2 (e+1)
  let m := w/b
  let r := w%b
  let O := coordinateOrder w b
  let applyQ := chunkQuery (K := K) O
  let P' := fun ω => translate applyQ (P ω)
  have responses (A:BlockWord (Word b) (Word r) m→ZMod 2) (ω:Ω) :=
    translation applyQ root globalRead (A∘(chunk O)) A (fun q => chunk_root O q A) (P ω)
  have pr (A:BlockWord (Word b) (Word r) m→ZMod 2) : Adaptive.probability μ globalRead A P'=Adaptive.probability μ root (A∘(chunk O)) P := by
    apply Finset.sum_congr rfl
    intro ω _; exact congrArg (fun val => μ ω*Adaptive.score val) (responses A ω).1
  have cost : Adaptive.expected μ globalRead (0:BlockWord (Word b) (Word r) m→ZMod 2) P'=Adaptive.expected μ root (0:Table w) P := by
    apply Finset.sum_congr rfl
    intro ω _; exact congrArg (fun n:ℕ => μ ω*(n:ℝ)) (responses 0 ω).2
  have room : e<Fintype.card (Word b) := by
    change e<Fintype.card (Fin b→Bool)
    simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using Nat.le_pow_clog (by decide : 1<2) (e+1)
  rw [←cost]
  apply adaptive_blocks (fun _:Fin r => false) e size room μ positive P' ε ((pr 0).le.trans zero)
  intro A sat
  rw [pr]
  obtain ⟨x,h⟩ := sat
  exact yes _ ⟨(chunk O).symm x,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h⟩

end Paper7.NormalBarrier.FieldProbe

#print axioms Paper7.NormalBarrier.FieldProbe.chunk_root
#print axioms Paper7.NormalBarrier.FieldProbe.original_field_lower
