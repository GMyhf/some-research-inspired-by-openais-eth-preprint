import Paper7.FinitePrecisionDensePromise
import Paper7.DenseGridSlotRate
import Paper7.BinaryCircuit

/-! An exact renaming from the two numerical vertex-table files to the
half-edge variables used by the Euclidean price. The bipartite and the
geometric orientations of an edge may be opposite. -/
noncomputable section
namespace Paper7.DenseGridPrice
open BalancedFactors EuclideanCuts ProductContraction MvPolynomial
open scoped BigOperators

structure Coloring {V E : Type} (p : E → Bool → V) (L U : Type) where
  vertices : (L ⊕ U) ≃ V
  left : E → L
  right : E → U
  side : E → Bool
  atLeft : ∀ e, p e (side e) = vertices (.inl (left e))
  atRight : ∀ e, p e (!(side e)) = vertices (.inr (right e))

namespace Coloring
variable {V E L U : Type} {p : E → Bool → V} (g : Coloring p L U) {q : ℕ}
private theorem two {b c : Bool} (ne : b≠c) : b=(!c) := by cases b <;> cases c <;> simp_all

theorem left_end {v : L} {e : E} {b : Bool} (h : p e b = g.vertices (.inl v)) :
    b=g.side e ∧ g.left e=v := by
  by_cases same : b=g.side e
  · exact ⟨same,Sum.inl.inj (g.vertices.injective ((g.atLeft e).symm.trans (same ▸ h)))⟩
  · have contra := g.vertices.injective ((g.atRight e).symm.trans ((two same) ▸ h))
    nomatch contra

theorem right_end {v : U} {e : E} {b : Bool} (h : p e b = g.vertices (.inr v)) :
    b=(!(g.side e)) ∧ g.right e=v := by
  by_cases same : b=(!(g.side e))
  · exact ⟨same,Sum.inr.inj (g.vertices.injective ((g.atRight e).symm.trans (same ▸ h)))⟩
  · have eq_ : b=g.side e := by simpa only [Bool.not_not] using two same
    have contra := g.vertices.injective ((g.atLeft e).symm.trans (eq_ ▸ h))
    nomatch contra

def rename_ : RawPair g.left g.right (Fin q) → SlotVar p (fun _ => q)
  | .inl ⟨v,z⟩ => ⟨g.vertices (.inl v),fun e _ h => z ⟨e,(g.left_end h).2⟩⟩
  | .inr ⟨v,z⟩ => ⟨g.vertices (.inr v),fun e _ h => z ⟨e,(g.right_end h).2⟩⟩

theorem injective : Function.Injective (rename_ (q:=q) g) := by
  rintro (⟨v,z⟩|⟨v,z⟩) (⟨u,y⟩|⟨u,y⟩) h
  · have k := Sum.inl.inj (g.vertices.injective (congrArg Sigma.fst h))
    subst u
    have vals := eq_of_heq (Sigma.mk.inj h).2
    have yes : z=y := by
      funext i
      rcases i with ⟨e,he⟩
      have same : p e (g.side e) = g.vertices (.inl v) := (g.atLeft e).trans (by rw [he])
      exact congrFun (congrFun (congrFun vals e) (g.side e)) same
    rw [yes]
  · have bad := g.vertices.injective (congrArg Sigma.fst h);nomatch bad
  · have bad := g.vertices.injective (congrArg Sigma.fst h);nomatch bad
  · have k := Sum.inr.inj (g.vertices.injective (congrArg Sigma.fst h))
    subst u
    have vals := eq_of_heq (Sigma.mk.inj h).2
    have yes : z=y := by
      funext i
      rcases i with ⟨e,he⟩
      have same : p e (!(g.side e)) = g.vertices (.inr v) := (g.atRight e).trans (by rw [he])
      exact congrFun (congrFun (congrFun vals e) (!(g.side e))) same
    rw [yes]

def emb : RawPair g.left g.right (Fin q) ↪ SlotVar p (fun _ => q) := ⟨g.rename_,g.injective⟩
def rowPin (x : Labels (fun _ : E => q)) (v : L) (i : Ports g.left v) := x i (g.side i)
def colPin (x : Labels (fun _ : E => q)) (v : U) (i : Ports g.right v) := x i (!(g.side i))

variable [Fintype E] [Fintype V] [Fintype L] [Fintype U] [DecidableEq E] [DecidableEq V] [DecidableEq L] [DecidableEq U]

omit [Fintype E] [Fintype V] [Fintype L] [Fintype U] [DecidableEq E] [DecidableEq V] [DecidableEq L] [DecidableEq U] in
theorem names (x : Labels (fun _ : E => q)) (v : L⊕U) :
    g.emb (ProductContraction.chosen g.left g.right (g.rowPin x) (g.colPin x) v) =
      BalancedFactors.chosen p _ x (g.vertices v) := by
  cases v with
  | inl v =>
    apply congrArg (Sigma.mk (g.vertices (.inl v)));funext e b h
    exact congrArg (x e) (g.left_end h).1.symm
  | inr v =>
    apply congrArg (Sigma.mk (g.vertices (.inr v)));funext e b h
    exact congrArg (x e) (g.right_end h).1.symm

omit [Fintype E] [DecidableEq E] in
theorem exponent (x : Labels (fun _ : E => q)) :
    ((allBlocks (L⊕U)).embDomain (ProductContraction.chosen g.left g.right (g.rowPin x) (g.colPin x))).embDomain g.emb =
       selection (BalancedFactors.chosen p _ x) Finset.univ := by
  classical
  have all_ : allBlocks (L⊕U)=indicator Finset.univ := by ext j; simp [allBlocks]
  rw [all_,←selection,selection_sum,selection_sum,Finsupp.embDomain_eq_mapDomain,Finsupp.mapDomain_finset_sum]
  simp only [Finsupp.mapDomain_single,names]
  exact g.vertices.sum_comp (fun v => Finsupp.single (BalancedFactors.chosen p _ x v) 1)

omit [Fintype V] [Fintype L] [Fintype U] [DecidableEq E] [DecidableEq V] [DecidableEq L] [DecidableEq U] in
theorem indicator_wire {K : Type} [Field K] (x : Labels (fun _ : E => q)) :
    (if assignment g.left (g.rowPin x)=assignment g.right (g.colPin x) then (1:K) else 0) =
       wireTensor _ x := by
  classical
  have ends_ (e : E) : x e (g.side e)=x e (!g.side e) ↔ x e false=x e true := by cases h : g.side e <;> simp [eq_comm]
  by_cases ok : assignment g.left (g.rowPin x)=assignment g.right (g.colPin x)
  · have all_ (e : E) := (ends_ e).mp (congrFun ok e)
    simp [ok,wireTensor,all_]
  · have some_ : ¬∀e,x e false=x e true := by
      intro yes;apply ok;funext e;exact (ends_ e).mpr (yes e)
    obtain ⟨e,bad⟩ := not_forall.mp some_
    rw [if_neg ok,wireTensor,Finset.prod_eq_zero (Finset.mem_univ e) (by simp [bad])]

omit [DecidableEq E] in
theorem tensor {K : Type} [Field K] (P : MvPolynomial (RawPair g.left g.right (Fin q)) K)
    (slots : ∀ ρ σ,coeff ((allBlocks (L⊕U)).embDomain (ProductContraction.chosen g.left g.right ρ σ)) P =
      if assignment g.left ρ=assignment g.right σ then 1 else 0) :
    coefficients (Fintype.card V) (rename g.emb P) ∘ slotIndex p (fun _ => q) = wireTensor (fun _ => q) := by
  funext x
  change coeff (selection (BalancedFactors.chosen p _ x) Finset.univ) (rename g.emb P) = _
  rw [← g.exponent,coeff_rename_embDomain,slots,g.indicator_wire]

end Coloring
end Paper7.DenseGridPrice
#print axioms Paper7.DenseGridPrice.Coloring.exponent
#print axioms Paper7.DenseGridPrice.Coloring.tensor
