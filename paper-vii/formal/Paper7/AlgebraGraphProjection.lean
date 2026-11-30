import Paper7.AlgebraBalancedWires

/-! A smaller graph polynomial is a literal variable-or-constant projection
of any endpoint-preserving supergraph, with all extra edges pinned to one label. -/

namespace Paper7.BalancedFactors

open Finset MvPolynomial EuclideanCuts
open scoped BigOperators

variable {V E W F K : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] [Field K]

structure Subgraph (p : E → Bool → V) (P : F → Bool → W) where
  vert : V ↪ W
  edge : E ↪ F
  ends : ∀e b,P (edge e) b=vert (p e b)

namespace Subgraph

variable {p : E → Bool → V} {P : F → Bool → W} (h : Subgraph p P) {q : ℕ}
local notation "Lab" => fun _ => q

private def legal (base : Fin q) (v : W) (x : Local (fun _ : F => q) P v) : Prop :=
  ∀ e (b : Bool) (hv : P e b=v), e∉Set.range h.edge → x e b hv=base

/-- The image of a large variable is zero on an illegal padding label, one
outside the small vertex set, or exactly one restricted small vertex variable. -/
noncomputable def imageVariable (base : Fin q) : SlotVar P Lab → Poly (SlotVar p Lab) K := by
  classical
  intro v
  exact if legal h base v.1 v.2 then
    if hv : v.1∈Set.range h.vert then
      X ⟨hv.choose,fun e b he => v.2 (h.edge e) b ((h.ends e b).trans ((congrArg h.vert he).trans hv.choose_spec))⟩ else 1
    else 0

noncomputable def substitution (base : Fin q) : Poly (SlotVar P Lab) K →+* Poly (SlotVar p Lab) K :=
  eval₂Hom C (imageVariable h base)

private def clean (base : Fin q) (a : F → Fin q) : Prop := ∀f,f∉Set.range h.edge → a f=base

private noncomputable def extend (base : Fin q) (a : E → Fin q) (f : F) : Fin q := by
  classical exact if he : f∈Set.range h.edge then a he.choose else base

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype W] [DecidableEq W] [Fintype F] in
private theorem extend_self (base : Fin q) (a : E → Fin q) (e : E) : extend h base a (h.edge e)=a e := by
  classical
  let he : h.edge e∈Set.range h.edge := Set.mem_range_self e
  rw [extend,dif_pos he,h.edge.injective he.choose_spec]

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype W] [DecidableEq W] [Fintype F] in
private theorem extend_clean (base : Fin q) (a : E → Fin q) : clean h base (extend h base a) := by
  intro f hf; simp [extend,hf]

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype W] [DecidableEq W] [Fintype F] in
private theorem recover (base : Fin q) (a : F → Fin q) (hc : clean h base a) : extend h base (a ∘ h.edge)=a := by
  classical
  funext f
  by_cases hi : f∈Set.range h.edge
  · obtain ⟨e,rfl⟩ := hi; exact extend_self h _ _ _
  · simp [extend,hi,hc _ hi]

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F] [DecidableEq F] in
private theorem variable_on (base : Fin q) (a : F → Fin q) (hc : clean h base a) (v : V) :
    imageVariable (K:=K) h base (chosen P Lab (fun f _ => a f) (h.vert v)) =
      X (chosen p Lab (fun e _ => a (h.edge e)) v) := by
  classical
  have hl : legal h base (h.vert v) (fun f _ _ => a f) := fun f _ _ he => hc f he
  let hv : h.vert v∈Set.range h.vert := Set.mem_range_self v
  unfold imageVariable chosen
  dsimp only [Function.Embedding.coeFn_mk]
  rw [if_pos hl,dif_pos hv]
  have hch : hv.choose=v := h.vert.injective hv.choose_spec
  exact congrArg X (congrArg (chosen p Lab (fun e _ => a (h.edge e))) hch)

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype W] [Fintype F] [DecidableEq F] in
private theorem variable_off (base : Fin q) (a : F → Fin q) (hc : clean h base a) (v : W)
    (hv : v∉Set.range h.vert) : imageVariable (K:=K) h base (chosen P Lab (fun f _ => a f) v)=1 := by
  classical
  have hl : legal h base v (fun f _ _ => a f) := fun f _ _ he => hc f he
  simp [imageVariable,chosen,hl,hv]

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
private theorem monomial_bad (base : Fin q) (a : F → Fin q) (hc : ¬clean h base a) :
    (∏v : W,imageVariable (K:=K) h base (chosen P Lab (fun f _ => a f) v))=0 := by
  classical
  unfold clean at hc
  push_neg at hc
  obtain ⟨f,hf,hne⟩ := hc
  apply Finset.prod_eq_zero (Finset.mem_univ (P f false))
  have hl : ¬legal h base (P f false) (fun g _ _ => a g) := fun h => hne (h f false rfl hf)
  simp [imageVariable,chosen,hl]

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F] in
private theorem monomial_clean (base : Fin q) (a : F → Fin q) (hc : clean h base a) :
    (∏v : W,imageVariable (K:=K) h base (chosen P Lab (fun f _ => a f) v))=
      ∏v : V,X (chosen p Lab (fun e _ => a (h.edge e)) v) := by
  classical
  let f (v : W) := imageVariable (K:=K) h base (chosen P Lab (fun i _ => a i) v)
  let U := Finset.univ.map h.vert
  have ht : ∏v:W,f v = ∏v∈U,f v := (Finset.prod_subset (Finset.subset_univ _) (fun v _ hv =>
    variable_off h base a hc v (by simpa [U] using hv))).symm
  rw [show (∏v : W,imageVariable (K:=K) h base (chosen P Lab (fun i _ => a i) v))=∏v,f v from rfl,ht]
  rw [show U=Finset.univ.map h.vert from rfl,Finset.prod_map]
  exact Finset.prod_congr rfl fun v _ => variable_on h base a hc v

omit [DecidableEq V] in
/-- Exact polynomial identity, including the contributions of every large
assignment and the unique zero-padded extension of each small assignment. -/
theorem graph_projection (base : Fin q) : substitution h base (graphPolynomial P Lab : Poly _ K)=graphPolynomial p Lab := by
  classical
  let f (a : F → Fin q) := ∏v : W,imageVariable (K:=K) h base (chosen P Lab (fun e _ => a e) v)
  let r (a : E → Fin q) := ∏v : V,(X (chosen p Lab (fun e _ => a e) v) : Poly _ K)
  have hi : Function.Injective (extend h base) := by
    intro a b he; funext e; simpa [extend_self] using congrFun he (h.edge e)
  let emb : (E → Fin q) ↪ (F → Fin q) := ⟨extend h base,hi⟩
  have hc (a : F → Fin q) (ha : a∉Finset.univ.map emb) : f a=0 := by
    apply monomial_bad
    intro clean
    apply ha
    exact Finset.mem_map.mpr ⟨a ∘ h.edge,mem_univ _,recover h base a clean⟩
  have hmap (a : E → Fin q) : f (emb a)=r a := by
    dsimp only [f,r,emb,Function.Embedding.coeFn_mk]
    rw [monomial_clean h base _ (extend_clean h base a)]
    simp only [extend_self]
  change substitution h base (∑a : F → Fin q,∏v : W,X (chosen P Lab (fun e _ => a e) v))=∑a,r a
  simp only [substitution,map_sum,map_prod,eval₂Hom_X']
  change ∑ a,f a=∑a,r a
  rw [←Finset.sum_subset (s₁:=Finset.univ.map emb) (s₂:=Finset.univ) (Finset.subset_univ _) (fun a _ ha => hc a ha),Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => hmap a

#print axioms graph_projection

end Subgraph

end Paper7.BalancedFactors
