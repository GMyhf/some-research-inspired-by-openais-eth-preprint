import Paper7.NormalBarrierMatching

/-! The pinned subbox for a real induced crossing matching.  The two
owners receive independent words, with a single public value outside
the chosen endpoints. A vertex cover becomes subset inclusion. -/

noncomputable section
namespace Paper7.NormalBarrier.Crossing
open DNNF
variable {V:Type} [DecidableEq V] [Fintype V] {G:Graph V} {S:Finset V}

abbrev left (p:V×V) := p.1
abbrev right (p:V×V) := p.2

theorem Matching.cross_props (M:Matching G S) (p:M.edges) :
    left p.val∈S ∧ right p.val∉S ∧ right p.val∈G.adj (left p.val) :=
  (Finset.mem_filter.mp (M.crosses p.property)).2

theorem Matching.same_if_close (M:Matching G S) {a c:V} {p q:M.edges} (ha:a∈ends p.val) (hc:c∈ends q.val)
    (near:c∈G.closed a) : p=q := by
  by_contra neq
  exact M.induced p.property q.property (fun eq => neq (Subtype.ext eq)) ⟨a,ha,c,hc,near⟩

theorem Matching.left_injective (M:Matching G S) : Function.Injective (fun p:M.edges => left p.val) := by
  intro p q eq
  apply M.same_if_close (a := left p.val) (c := left q.val) (by simp [ends]) (by simp [ends])
  dsimp only at eq
  rw [eq]; exact Finset.mem_insert_self .. 

theorem Matching.right_injective (M:Matching G S) : Function.Injective (fun p:M.edges => right p.val) := by
  intro p q eq
  apply M.same_if_close (a := right p.val) (c := right q.val) (by simp [ends]) (by simp [ends])
  dsimp only at eq
  rw [eq]; exact Finset.mem_insert_self ..

def sideTable {I:Type*} (f:I→V) (x:I→Bool) (fill:Bool) (v:V) : Bool := by
  classical exact if h:∃i,f i=v then x h.choose else fill

omit [Fintype V] [DecidableEq V] in
theorem side_named {I:Type*} (f:I→V) (inj:Function.Injective f) (x:I→Bool) (fill:Bool) (j:I) :
    sideTable f x fill (f j)=x j := by
  classical
  have h : ∃i,f i=f j := ⟨j,rfl⟩
  simp [sideTable,h,inj h.choose_spec]

def Matching.box (M:Matching G S) (x y:M.edges→Bool) (fill:Bool) :=
  mix S (sideTable (fun p => left p.val) x fill) (sideTable (fun p => right p.val) y fill)

theorem Matching.box_left (M:Matching G S) (x y:M.edges→Bool) (fill:Bool) (p:M.edges) :
    M.box x y fill (left p.val)=x p := by
  rw [Matching.box,mix,if_pos (M.cross_props p).1,side_named _ M.left_injective]

theorem Matching.box_right (M:Matching G S) (x y:M.edges→Bool) (fill:Bool) (p:M.edges) :
    M.box x y fill (right p.val)=y p := by
  rw [Matching.box,mix,if_neg (M.cross_props p).2.1,side_named _ M.right_injective]

theorem Matching.off_box (M:Matching G S) (x y:M.edges→Bool) (fill:Bool) (v:V) (outside:∀p:M.edges,v∉ends p.val) :
    M.box x y fill v=fill := by
  classical
  have l : ¬∃p:M.edges,left p.val=v := by
    rintro ⟨p,rfl⟩; exact outside p (by simp [ends])
  have r : ¬∃p:M.edges,right p.val=v := by
    rintro ⟨p,rfl⟩; exact outside p (by simp [ends])
  simp [Matching.box,mix,sideTable,l,r]

theorem Matching.in_box (M:Matching G S) (x y:M.edges→Bool) (fill:Bool) {v:V} (diff:M.box x y fill v≠fill) :
    ∃p:M.edges,v∈ends p.val := by
  by_contra! outside; exact diff (M.off_box x y fill v outside)

theorem Matching.cover_box (M:Matching G S) (x y:M.edges→Bool) :
    G.pos (M.box x y true)↔∀p,x p=true ∨ y p=true := by
  constructor
  · intro ok p
    simpa [M.box_left,M.box_right] using ok (left p.val) (right p.val) (M.cross_props p).2.2
  · intro localCover a c edge
    by_contra! dark
    obtain ⟨p,hp⟩ := M.in_box x y true dark.1
    obtain ⟨q,hq⟩ := M.in_box x y true dark.2
    have same := M.same_if_close hp hq (Finset.mem_insert_of_mem edge)
    subst q
    have hit := localCover p
    rcases Finset.mem_insert.mp hp with ha|ha <;> rcases Finset.mem_insert.mp hq with hc|hc
    · exact G.loopless _ (ha ▸ hc ▸ edge)
    · have hc' := Finset.mem_singleton.mp hc
      rcases hit with pos|pos
      · exact dark.1 (ha ▸ (M.box_left x y true p).trans pos)
      · exact dark.2 (hc' ▸ (M.box_right x y true p).trans pos)
    · have ha' := Finset.mem_singleton.mp ha
      rcases hit with pos|pos
      · exact dark.2 (hc ▸ (M.box_left x y true p).trans pos)
      · exact dark.1 (ha' ▸ (M.box_right x y true p).trans pos)
    · have ha' := Finset.mem_singleton.mp ha
      have hc' := Finset.mem_singleton.mp hc
      exact G.loopless _ (ha' ▸ hc' ▸ edge)

def rowBit (M:Matching G S) (U:Finset M.edges) (p:M.edges) := decide (p∉U)
def colBit (M:Matching G S) (T:Finset M.edges) (p:M.edges) := decide (p∈T)

theorem Matching.subset_box (M:Matching G S) (U T:Finset M.edges) :
    G.pos (M.box (rowBit M U) (colBit M T) true)↔U⊆T := by
  classical
  rw [M.cover_box]
  simp only [rowBit,colBit,decide_eq_true_eq]
  exact ⟨fun h a ha => (h a).resolve_left (not_not.mpr ha),fun h a => by by_cases ha:a∈U; exact Or.inr (h ha); exact Or.inl ha⟩

end Paper7.NormalBarrier.Crossing

#print axioms Paper7.NormalBarrier.Crossing.Matching.subset_box
