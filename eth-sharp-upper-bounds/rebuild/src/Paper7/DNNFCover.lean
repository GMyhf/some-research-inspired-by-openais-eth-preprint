import Paper7.DNNFRectangles
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A linear-size rectangular cover without an uncharged smoothing pass. If
a satisfied OR child drops past the balancing interval, use the edge and a
fixed carrier between its child and parent scopes. -/

namespace Paper7.DNNF

variable {V : Type} [Fintype V] [DecidableEq V] {g : ℕ}

structure Window (V : Type) where
  lo : Finset V
  hi : Finset V
  region : (V → Bool) → Prop

abbrev Name (g : ℕ) := Option (Fin g × Option Bool)

def window (D : DAG V g) : Name g → Window V
  | none => ⟨D.scope D.root, Finset.univ, fun x => D.sem x D.root⟩
  | some (i, none) => ⟨D.scope i, D.scope i, fun x => D.sem x i ∧ Context D x D.root i⟩
  | some (i, some b) =>
    match D.node i with
    | .branch false f =>
      ⟨D.scope (down i (f b)),D.scope i,fun x => D.sem x (down i (f b)) ∧ Context D x D.root i⟩
    | _ => ⟨∅,∅,fun _ => False⟩

def Balanced (n : ℕ) (S : Finset V) : Prop := n ≤ 3*S.card ∧ 3*S.card ≤ 2*n

def Feasible (n : ℕ) (W : Window V) := ∃ S, Balanced n S ∧ W.lo ⊆ S ∧ S ⊆ W.hi

omit [Fintype V] [DecidableEq V] in
theorem between_balanced {n : ℕ} (hn : 2≤n) {L H : Finset V} (lh : L⊆H)
    (small : 3*L.card ≤ n) (large : n ≤ 3*H.card) :
    ∃ S, Balanced n S ∧ L ⊆ S ∧ S ⊆ H := by
  let m := (n+2)/3
  have l : L.card ≤ m := by dsimp [m]; omega
  have h : m ≤ H.card := by dsimp [m]; omega
  obtain ⟨S,ls,sh,sc⟩ := Finset.exists_subsuperset_card_eq lh l h
  refine ⟨S,?_,ls,sh⟩
  unfold Balanced
  rw [sc]
  dsimp [m]
  omega

theorem window_rectangle (D : DAG V g) (hD : D.Decomp) (k : Name g) (S : Finset V)
    (hl : (window D k).lo ⊆ S) (hu : S ⊆ (window D k).hi) :
    Rectangle S (window D k).region := by
  rcases k with _ | ⟨i,b⟩
  · intro x y hx _
    exact (D.congr_sem D.root x _ (fun v hv => by simp [mix,hl hv])).mp hx
  · rcases b with _ | b
    · exact context_rectangle D hD i i S hl hu
    · cases hi : D.node i with
      | lit v s => simp [window,hi,Rectangle]
      | const c => simp [window,hi,Rectangle]
      | branch op f =>
        cases op
        · simp only [window,hi] at hl hu ⊢
          exact context_rectangle D hD i _ S hl hu
        · simp [window,hi,Rectangle]

theorem window_safe (D : DAG V g) (k : Name g) (x : V → Bool)
    (hx : (window D k).region x) : D.sem x D.root := by
  rcases k with _ | ⟨i,b⟩
  · exact hx
  · rcases b with _ | b
    · exact hx.2.graft hx.1
    · cases hi : D.node i with
      | lit v s => simp [window,hi] at hx
      | const c => simp [window,hi] at hx
      | branch op f =>
        cases op
        · simp only [window,hi] at hx
          apply hx.2.graft
          rw [DAG.sem.eq_1 D x i,hi]
          exact ⟨b,hx.1⟩
        · simp [window,hi] at hx

theorem hit_from (D : DAG V g) {n : ℕ} (hn : 2≤n) (i : Fin g) (x : V → Bool)
    (ctx : Context D x D.root i) (accept : D.sem x i) (lb : n≤3*(D.scope i).card) :
    ∃ k : Name g, Feasible n (window D k) ∧ (window D k).region x := by
  by_cases ub : 3*(D.scope i).card ≤ 2*n
  · exact ⟨some (i,none),⟨D.scope i,⟨lb,ub⟩,fun _ h => h,fun _ h => h⟩,accept,ctx⟩
  cases hi : D.node i with
  | lit v s =>
    rw [DAG.scope.eq_1 D i,hi] at ub
    simp only [Gate.scope,Finset.card_singleton] at ub
    omega
  | const c =>
    rw [DAG.scope.eq_1 D i,hi] at ub
    simp [Gate.scope] at ub
  | branch op f =>
    rw [DAG.sem.eq_1 D x i,hi] at accept
    cases op
    · obtain ⟨b,hb⟩ := accept
      by_cases lc : n ≤ 3*(D.scope (down i (f b))).card
      · exact hit_from D hn (down i (f b)) x
          (ctx.append (.step b hi (by simp) (.here _))) hb lc
      · refine ⟨some (i,some b),?_,?_⟩
        · simp only [window,hi,Feasible]
          exact between_balanced hn (D.scope_kid hi b) (by omega) lb
        · exact (by simpa only [window,hi] using And.intro hb ctx)
    · have hlr : (D.scope i).card ≤ (D.scope (down i (f false))).card + (D.scope (down i (f true))).card := by
        rw [DAG.scope.eq_1 D i,hi]
        exact Finset.card_union_le _ _
      obtain ⟨b,lb'⟩ : ∃ b, n ≤ 3*(D.scope (down i (f b))).card := by
        by_cases h : n ≤ 3*(D.scope (down i (f false))).card
        · exact ⟨false,h⟩
        · exact ⟨true,by omega⟩
      exact hit_from D hn (down i (f b)) x
        (ctx.append (.step b hi (fun _ => accept (!b)) (.here _))) (accept b) lb'
termination_by i.val
decreasing_by all_goals exact (f b).isLt

theorem window_hit (D : DAG V g) (hn : 2≤Fintype.card V) (x : V → Bool) (hx : D.sem x D.root) :
    ∃ k : Name g, Feasible (Fintype.card V) (window D k) ∧ (window D k).region x := by
  by_cases lb : Fintype.card V ≤ 3*(D.scope D.root).card
  · exact hit_from D hn D.root x (.here _) hx lb
  · refine ⟨none,?_,hx⟩
    change ∃ S, Balanced (Fintype.card V) S ∧ D.scope D.root ⊆ S ∧ S ⊆ Finset.univ
    apply between_balanced hn (Finset.subset_univ _) (by omega)
    rw [Finset.card_univ]
    omega

/-- All cuts are chosen before the input. There is one possible cell for the
root, one per gate, and two per possible long OR edge. -/
theorem balanced_rectangle_cover (D : DAG V g) (hD : D.Decomp) (hn : 2≤Fintype.card V) :
    ∃ (C : Finset (Name g)) (cut : Name g → Finset V) (R : Name g → (V → Bool) → Prop),
      C.card ≤ 3*g+1 ∧
      (∀ k ∈ C, Balanced (Fintype.card V) (cut k) ∧ Rectangle (cut k) (R k) ∧
        ∀ x, R k x → D.sem x D.root) ∧
      ∀ x, D.sem x D.root → ∃ k ∈ C, R k x := by
  classical
  let C := Finset.univ.filter fun k : Name g => Feasible (Fintype.card V) (window D k)
  let cut (k : Name g) := if h : Feasible (Fintype.card V) (window D k) then h.choose else ∅
  refine ⟨C,cut,fun k => (window D k).region,?_,?_,?_⟩
  · calc
      C.card ≤ Fintype.card (Name g) := Finset.card_le_univ _
      _ = _ := by simp [Name, Nat.mul_comm]
  · intro k hk
    have h := (Finset.mem_filter.mp hk).2
    have hc : cut k=h.choose := dif_pos h
    rw [hc]
    exact ⟨h.choose_spec.1,window_rectangle D hD k _ h.choose_spec.2.1 h.choose_spec.2.2,window_safe D k⟩
  · intro x hx
    obtain ⟨k,h,hx'⟩ := window_hit D hn x hx
    exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,hx'⟩

end Paper7.DNNF

#print axioms Paper7.DNNF.Context.graft
#print axioms Paper7.DNNF.Context.transfer
#print axioms Paper7.DNNF.balanced_rectangle_cover
