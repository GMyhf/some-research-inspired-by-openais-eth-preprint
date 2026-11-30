import Paper7.DNNFExplicitPrintedSemantics

/-! Every surviving oriented physical edge record has a unique source
coordinate, with four generator slots there. Identifying the two directions
therefore merges at most eight copies of any undirected edge. -/
namespace Paper7.DNNF.Explicit.Printed
abbrev Point := ℕ×ℕ

def swapEdge (e : Edge) : Edge := (e.2,e.1)
def ordered (a b : Point) : Prop := a.1<b.1 ∨ a.1=b.1 ∧ a.2≤b.2
instance (a b : Point) : Decidable (ordered a b) := by unfold ordered; infer_instance

def canon (e : Edge) := if ordered e.1 e.2 then e else swapEdge e

theorem total (a b : Point) : ordered a b ∨ ordered b a := by unfold ordered; omega

theorem both (a b : Point) (h : ordered a b) (k : ordered b a) : a=b := by
  unfold ordered at *; apply Prod.ext <;> omega

theorem canon_swap (e : Edge) : canon (swapEdge e)=canon e := by
  rcases e with ⟨a,b⟩
  change (if ordered b a then (b,a) else (a,b))=(if ordered a b then (a,b) else (b,a))
  by_cases h : ordered b a
  · by_cases k : ordered a b
    · rw [if_pos h,if_pos k,both _ _ h k]
    · rw [if_pos h,if_neg k]
  · have k := (total a b).resolve_right h
    rw [if_neg h,if_pos k]

theorem canon_eq (e f : Edge) : canon e=canon f ↔ e=f ∨ e=swapEdge f := by
  constructor
  · unfold canon
    split_ifs <;> intro h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (congrArg swapEdge h)
    · exact Or.inl (congrArg swapEdge h)
  · rintro (rfl|rfl)
    · rfl
    · exact canon_swap _

theorem point_origin (N x y : ℕ) (e : Edge) (h : e∈atPoint N x y) : e.1=(x,y) := by
  unfold atPoint at h
  simp only [List.mem_append] at h
  rcases h with h|h|h|h <;> split at h <;> simp_all

private theorem flat_count {A B : Type} [DecidableEq A] [BEq B] [LawfulBEq B]
    (owner : B→A) (f : A→List B) (source : ∀i b,b∈f i → owner b=i)
    (a : List A) (unique : a.Nodup) (z : B) :
    (a.flatMap f).count z=if owner z∈a then (f (owner z)).count z else 0 := by
  induction a with
  | nil => simp
  | cons i a ih =>
    rw [List.nodup_cons] at unique
    rw [List.flatMap_cons,List.count_append,ih unique.2]
    by_cases h : owner z=i
    · simp [h,unique.1]
    · have no : z∉f i := fun mz => h (source i z mz)
      simp [h,List.count_eq_zero.mpr no]

theorem directed_count (N : ℕ) (e : Edge) : (entries N).count e≤4 := by
  let row := fun x => (List.range N).flatMap (atPoint N x)
  have left (x : ℕ) (a : Edge) (ha : a∈row x) : a.1.1=x := by
    obtain ⟨y,_,hh⟩ := List.mem_flatMap.mp ha
    exact congrArg Prod.fst (point_origin N x y a hh)
  have second (x y : ℕ) (a : Edge) (ha : a∈atPoint N x y) : a.1.2=y :=
    congrArg Prod.snd (point_origin N x y a ha)
  change ((List.range N).flatMap row).count e≤4
  rw [flat_count (fun z : Edge => z.1.1) row left (List.range N) List.nodup_range e]
  split
  · change ((List.range N).flatMap (atPoint N e.1.1)).count e≤4
    rw [flat_count (fun z : Edge => z.1.2) (atPoint N e.1.1) (second _) (List.range N) List.nodup_range e]
    split
    · exact List.count_le_length.trans (atPoint_length _ _ _)
    · omega
  · omega

theorem unordered_count (N : ℕ) (e : Edge) : ((entries N).map canon).count (canon e)≤8 := by
  have hm (xs : List Edge) :
      (xs.map canon).count (canon e)≤xs.count e+xs.count (swapEdge e) := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons,List.count_cons]
      by_cases h : a=e
      · simp [h]; omega
      by_cases hv : a=swapEdge e
      · simp [hv,canon_swap]; omega
      have hn : canon a≠canon e := fun he => (canon_eq a e).mp he |>.elim h hv
      simp [h,hv,hn]; exact ih
  have h1 := directed_count N e
  have h2 := directed_count N (swapEdge e)
  exact (hm _).trans (by omega)

end Paper7.DNNF.Explicit.Printed
