import Paper7.AlgebraPermissionPhysicalSecret

/-! On the very same transcript, reserve the endpoints of compulsory arcs and
the high-degree vertices of the forbidden graph, including their two cycle
neighbours. Exact finite counts control the surviving physical population. -/

namespace Paper7.PermissionPureVertices

open Finset PermissionSecretTour PermissionSecretThreshold CycleCompletion
open scoped Classical BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
def ends (F : Finset (Arc V)) : Finset V := F.biUnion (fun e => {e.val.1,e.val.2})

omit [Fintype V] in
theorem ends_bound (F : Finset (Arc V)) : (ends F).card ≤ 2*F.card := by
  apply (card_biUnion_le ..).trans
  have pair (e : Arc V) : ({e.val.1,e.val.2} : Finset V).card = 2 := card_pair e.property
  simp [pair,Nat.mul_comm]

def degree (F : Finset (Arc V)) (x : V) : ℕ :=
  ∑ e ∈ F, ((if e.val.1=x then 1 else 0) + (if e.val.2=x then 1 else 0))

theorem degree_sum (F : Finset (Arc V)) : (∑ x, degree F x) = 2*F.card := by
  unfold degree
  rw [sum_comm]
  simp [sum_add_distrib,Nat.mul_comm]

omit [Fintype V] in
theorem counts (F : Finset (Arc V)) (x : V) : degree F x = (F.filter (fun e => e.val.1=x ∨ e.val.2=x)).card := by
  rw [degree,Finset.card_filter]
  apply sum_congr rfl
  intro e _
  by_cases a : e.val.1=x <;> by_cases b : e.val.2=x <;> simp [a,b]
  exact (e.property (a.trans b.symm)).elim

def beta : ℕ := 1000000
def heavy (F : Finset (Arc V)) := univ.filter (fun v => Fintype.card V < beta * degree F v)

theorem heavy_cost (F : Finset (Arc V)) :
    (heavy F).card * Fintype.card V ≤ beta * (2*F.card) := by
  have each (x) (hx : x∈heavy F) : Fintype.card V ≤ beta*degree F x := ((mem_filter.mp hx).2).le
  calc
    _ = ∑ _x∈heavy F, Fintype.card V := by simp
    _ ≤ ∑ x∈heavy F, beta * degree F x := sum_le_sum each
    _ ≤ ∑ x, beta*degree F x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
    _ = _ := by rw [←mul_sum,degree_sum]

def bad (F₀ F₁ : Finset (Arc V)) := ends F₁ ∪ heavy F₀

theorem ceiling {f N : ℕ} (h : f < threshold N) : scale*f < 16*N := by
  unfold threshold scale at *
  omega

theorem few_ends {m f N : ℕ} (hm : m ≤ 2*f) (h : scale*f < 16*N) : beta*m ≤ N := by
  unfold beta scale at *
  omega

theorem scale_beta : beta*beta=scale := by norm_num [beta,scale]

theorem bad_bound (F₀ F₁ : Finset (Arc V)) (n : 0<Fintype.card V)
    (forbidden : scale*F₀.card ≤ Fintype.card V*(Fintype.card V-1))
    (compulsory : F₁.card < threshold (Fintype.card V)) :
    beta * (bad F₀ F₁).card ≤ 3*Fintype.card V := by
  let N := Fintype.card V
  have HC := Nat.mul_le_mul_left beta (heavy_cost F₀)
  have heav : beta*(heavy F₀).card ≤ 2*N := by
    apply Nat.le_of_mul_le_mul_right (c:=N) _ n
    calc
      _ = beta*((heavy F₀).card*N) := by ring
      _ ≤ beta * (beta*(2*F₀.card)) := HC
      _ = 2*(scale*F₀.card) := by rw [←scale_beta];ring
      _ ≤ 2*(N*(N-1)) := Nat.mul_le_mul_left 2 forbidden
      _ ≤ (2*N)*N := by rw [Nat.mul_assoc];exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have pos : beta*(ends F₁).card ≤ N := few_ends (ends_bound F₁) (ceiling compulsory)
  have tot := Nat.mul_le_mul_left beta (card_union_le (ends F₁) (heavy F₀))
  rw [Nat.mul_add] at tot
  exact tot.trans ((Nat.add_le_add pos heav).trans_eq (by dsimp [N];ring))

def reserved (z : Spanning V) (B : Finset V) := B ∪ B.image z.val ∪ B.image z.val.symm

omit [Fintype V] in
theorem reserved_bound (z : Spanning V) (B : Finset V) : (reserved z B).card ≤ 3*B.card := by
  have f := card_image_le (s:=B) (f:=⇑z.val)
  have r := card_image_le (s:=B) (f:=⇑z.val.symm)
  have u := card_union_le B (B.image z.val)
  have v := card_union_le (B ∪ B.image z.val) (B.image z.val.symm)
  dsimp [reserved]
  omega

theorem pure (z : Spanning V) (F₀ F₁ : Finset (Arc V)) (x : V)
    (untouched : x∉reserved z (bad F₀ F₁)) :
    x∉ends F₁ ∧ beta*degree F₀ x ≤ Fintype.card V := by
  have nb : x∉bad F₀ F₁ := fun h => untouched (mem_union_left _ (mem_union_left _ h))
  exact ⟨fun h => nb (mem_union_left _ h),le_of_not_gt (fun h => nb (mem_union_right _
    (mem_filter.mpr ⟨mem_univ _,h⟩)))⟩

theorem contains_compelled (z : Spanning V) (F₀ F₁ : Finset (Arc V))
    (e : Arc V) (h : e∈F₁) : e.val.1∈reserved z (bad F₀ F₁) ∧ e.val.2∈reserved z (bad F₀ F₁) := by
  have end_ (x : V) (hx : x∈({e.val.1,e.val.2}:Finset V)) : x∈reserved z (bad F₀ F₁) :=
    mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨e,h,hx⟩)))
  exact ⟨end_ _ (by simp),end_ _ (by simp)⟩

#print axioms degree_sum
#print axioms bad_bound
#print axioms reserved_bound
#print axioms pure

end Paper7.PermissionPureVertices
