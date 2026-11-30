import Paper7.ExplicitFourMultiplicity
import Paper7.DNNFExplicitCompactOriginal

/-! A finite ordinary record pass writes the simple unordered graph. Its
row comparisons and its output fields are priced from the same explicit
four-offset records printed by the source machine. -/
namespace Paper7.DNNF.Explicit.Printed

def lookup (e : Edge) : List Edge → Bool × ℕ
  | [] => (false,0)
  | f::fs => if e=f then (true,1) else
      let t := lookup e fs
      (t.1,t.2+1)

theorem lookup_checked (e : Edge) (xs : List Edge) :
    ((lookup e xs).1=true ↔ e∈xs) ∧ (lookup e xs).2≤xs.length := by
  induction xs with
  | nil => simp [lookup]
  | cons f fs ih =>
    by_cases same : e=f
    · simp [lookup,same]
    · simp [lookup,same,ih.1]; omega

def compact : List Edge → List Edge × ℕ
  | [] => ([],0)
  | e::xs =>
    let prior := compact xs
    let code := canon e
    let found := lookup code prior.1
    (if found.1 then prior.1 else code::prior.1,prior.2+1+found.2)

theorem compact_mem (xs : List Edge) (e : Edge) : e∈(compact xs).1 ↔ ∃x∈xs,canon x=e := by
  induction xs with
  | nil => simp [compact]
  | cons x xs ih =>
    have rhs : (∃v∈x::xs,canon v=e) ↔ canon x=e ∨ ∃v∈xs,canon v=e := by
      constructor
      · rintro ⟨v,mem,hv⟩
        rcases List.mem_cons.mp mem with eq|rest
        · exact Or.inl (eq ▸ hv)
        · exact Or.inr ⟨v,rest,hv⟩
      · rintro (eq|⟨v,mem,hv⟩)
        · exact ⟨x,List.mem_cons_self,eq⟩
        · exact ⟨v,List.mem_cons_of_mem _ mem,hv⟩
    rw [rhs]; simp only [compact]
    by_cases seen : (lookup (canon x) (compact xs).1).1=true
    · rw [if_pos seen]
      exact ⟨fun h=>Or.inr (ih.mp h),fun q=>q.elim
        (fun eq=>eq ▸ (lookup_checked ..).1.mp seen) ih.mpr⟩
    · rw [if_neg seen,List.mem_cons,ih]
      exact or_congr eq_comm Iff.rfl

theorem compact_bounds (xs : List Edge) :
    (compact xs).1.Nodup ∧ (compact xs).1.length≤xs.length ∧ (compact xs).2≤xs.length^2 := by
  induction xs with
  | nil => simp [compact]
  | cons e xs ih =>
    have hb := (lookup_checked (canon e) (compact xs).1).2
    have fee : (compact xs).2+1+(lookup (canon e) (compact xs).1).2≤(xs.length+1)^2 := by
      nlinarith only [ih.2.1,ih.2.2,hb]
    simp only [compact,List.length_cons]
    by_cases seen : (lookup (canon e) (compact xs).1).1=true
    · rw [if_pos seen];exact ⟨ih.1,(ih.2.1).trans (Nat.le_succ _),fee⟩
    · rw [if_neg seen,List.nodup_cons,List.length_cons]
      exact ⟨⟨fun h => seen ((lookup_checked ..).1.mpr h),ih.1⟩,Nat.succ_le_succ ih.2.1,fee⟩

def simple (N : ℕ) := (compact (entries N)).1

theorem simple_mem (N : ℕ) (e : Edge) :
    canon e∈simple N ↔ e∈entries N ∨ swapEdge e∈entries N := by
  rw [simple,compact_mem]
  constructor
  · rintro ⟨f,hf,eq⟩
    rcases (canon_eq f e).mp eq with h|h <;> subst f
    · exact Or.inl hf
    · exact Or.inr hf
  · rintro (h|h)
    · exact ⟨e,h,rfl⟩
    · exact ⟨swapEdge e,h,canon_swap _⟩

theorem simple_pos (N : ℕ) [NeZero N] (x : Square N→Bool) :
    (∀e∈simple N,x (vertex N e.1)=true ∨ x (vertex N e.2)=true) ↔ (graph N).pos x := by
  rw [←entries_pos N x]
  have accept (e : Edge) :
      (x (vertex N (canon e).1)=true ∨ x (vertex N (canon e).2)=true) ↔
       (x (vertex N e.1)=true ∨ x (vertex N e.2)=true) := by
    rw [canon];split
    · exact Iff.rfl
    · exact or_comm
  constructor
  · intro h f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    exact (accept e).mp (h _ ((simple_mem N e).mpr (Or.inl he)))
  · intro h f hf
    obtain ⟨e,he,rfl⟩ := (compact_mem (entries N) f).mp hf
    exact (accept e).mpr (h _ (List.mem_map.mpr ⟨e,he,rfl⟩))

def simpleFile (N : ℕ) := CompactFile.encode CompactFile.edge (simple N)

theorem file_checked (N : ℕ) :
    CompactFile.decode CompactFile.edge (simpleFile N)=some (simple N,[]) ∧
    (simple N).Nodup ∧ (simple N).length≤4*(N*N) ∧
    (compact (entries N)).2≤(4*(N*N))^2 ∧
    (simpleFile N).length≤CompactFile.wordBound (simple N).length+
      4*CompactFile.wordBound N*(simple N).length := by
  have bounds := compact_bounds (entries N)
  refine ⟨by simpa [simpleFile] using CompactFile.decoded CompactFile.edge CompactFile.edge_segment (simple N) [],
    bounds.1,bounds.2.1.trans (entries_length N),bounds.2.2.trans (Nat.pow_le_pow_left (entries_length N) 2),?_⟩
  apply CompactFile.body_bound
  intro e he
  obtain ⟨f,hf,rfl⟩ := (compact_mem (entries N) e).mp he
  obtain ⟨a,b,c,d⟩ := CompactFile.ranges N f hf
  have ha := CompactFile.field_bound _ _ a.le
  have hb := CompactFile.field_bound _ _ b.le
  have hc := CompactFile.field_bound _ _ c.le
  have hd := CompactFile.field_bound _ _ d.le
  rcases f with ⟨⟨u,v⟩,⟨s,t⟩⟩
  dsimp only at ha hb hc hd
  rw [canon]; split
  · rw [CompactFile.edge_bits];simp only [List.length_append];omega
  · rw [swapEdge,CompactFile.edge_bits];simp only [List.length_append];omega

end Paper7.DNNF.Explicit.Printed
