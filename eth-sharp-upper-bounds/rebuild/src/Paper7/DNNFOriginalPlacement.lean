import Paper7.DNNFOriginalTree

/-! Read the primal-graph decomposition itself. Pairwise bag coverage of a
constraint finds an actual containing bag and routes the constraint to one
original node. No placement function is supplied to the compiler. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree
open Finset
open scoped Classical

structure Constraint (V : Type) where
  vars : Finset V
  test : (vars → Bool) → Bool

def Constraint.read (c : Constraint V) (z : V → Bool) : Bool := c.test (fun i => z i.val)

namespace Tree
variable {V : Type} [DecidableEq V]

/-- Includes diagonal pairs, so the primal-graph vertex condition covers
singleton constraints. An empty constraint imposes no occurrence requirement. -/
def covers (t : Tree V) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, ∃ i, u ∈ t.atBag i ∧ v ∈ t.atBag i

theorem shared_roots (p q : Tree V) (conn : (attach p q).connected) {v : V}
    (hp : v ∈ p.scope) (hq : v ∈ q.scope) : v ∈ p.bag ∧ v ∈ q.bag :=
  mem_inter.mp (((connected_iff p q).mp conn).2.2 (mem_inter.mpr ⟨hp,hq⟩))

theorem covers_left (p q : Tree V) (conn : (attach p q).connected) (s : Finset V)
    (cover : (attach p q).covers s) (inside : s ⊆ p.scope) : p.covers s := by
  intro u hu v hv
  obtain ⟨i,ui,vi⟩ := cover u hu v hv
  cases i with
  | inl j => exact ⟨j,ui,vi⟩
  | inr j =>
    refine ⟨p.root, ?_, ?_⟩
    · rw [root_bag]
      exact (shared_roots p q conn (inside hu) ((scope_iff q u).mpr ⟨j,ui⟩)).1
    · rw [root_bag]
      exact (shared_roots p q conn (inside hv) ((scope_iff q v).mpr ⟨j,vi⟩)).1

theorem covers_right (p q : Tree V) (conn : (attach p q).connected) (s : Finset V)
    (cover : (attach p q).covers s) (outside : ¬ s ⊆ p.scope) : q.covers s := by
  obtain ⟨a,ha,miss⟩ := Finset.not_subset.mp outside
  have inside (v : V) (hv : v ∈ s) : v ∈ q.scope := by
    obtain ⟨i,ai,vi⟩ := cover a ha v hv
    cases i with
    | inl j => exact (miss ((scope_iff p a).mpr ⟨j,ai⟩)).elim
    | inr j => exact (scope_iff q v).mpr ⟨j,vi⟩
  intro u hu v hv
  obtain ⟨i,ui,vi⟩ := cover u hu v hv
  cases i with
  | inr j => exact ⟨j,ui,vi⟩
  | inl j =>
    refine ⟨q.root, ?_, ?_⟩
    · rw [root_bag]
      exact (shared_roots p q conn ((scope_iff p u).mpr ⟨j,ui⟩) (inside u hu)).2
    · rw [root_bag]
      exact (shared_roots p q conn ((scope_iff p v).mpr ⟨j,vi⟩) (inside v hv)).2

def locate : (t : Tree V) → Finset V → t.Vertex
  | .single _, _ => ()
  | .attach p q, s =>
    if s ⊆ p.scope then .inl (locate p s) else .inr (locate q s)

theorem locate_contains (t : Tree V) (s : Finset V) (conn : t.connected) (cover : t.covers s) :
    s ⊆ t.atBag (t.locate s) := by
  induction t with
  | single b =>
    intro u hu
    obtain ⟨_,h,_⟩ := cover u hu u hu
    exact h
  | attach p q hp hq =>
    obtain ⟨cp,cq,_⟩ := (connected_iff p q).mp conn
    by_cases test : s ⊆ p.scope
    · simpa only [locate,if_pos test,atBag,Sum.elim_inl] using
        hp cp (covers_left p q conn s cover test)
    · simpa only [locate,if_neg test,atBag,Sum.elim_inr] using
        hq cq (covers_right p q conn s cover test)

def leftPart (p : Tree V) (cs : List (Constraint V)) :=
  cs.filter (fun c => decide (c.vars ⊆ p.scope))

def rightPart (p : Tree V) (cs : List (Constraint V)) :=
  cs.filter (fun c => !decide (c.vars ⊆ p.scope))

def rowExtension (b : Finset V) (a : b → Bool) : V → Bool :=
  fun v => if h : v ∈ b then a ⟨v,h⟩ else false

def localBag (b : Finset V) (cs : List (Constraint V)) : Bag V where
  vars := b
  rows := univ.filter (fun a => cs.all (fun c => c.read (rowExtension b a)))

def place : Tree V → List (Constraint V) → Tree V
  | .single b, cs => .single (localBag b.vars cs)
  | .attach p q, cs => .attach (place p (leftPart p cs)) (place q (rightPart p cs))

theorem place_shape (t : Tree V) (cs : List (Constraint V)) :
    (t.place cs).bag = t.bag ∧ (t.place cs).scope = t.scope ∧ (t.place cs).size = t.size := by
  induction t generalizing cs with
  | single => exact ⟨rfl,rfl,rfl⟩
  | attach p q hp hq =>
    obtain ⟨pb,ps,pn⟩ := hp (leftPart p cs)
    obtain ⟨_,qs,qn⟩ := hq (rightPart p cs)
    exact ⟨pb,congrArg₂ (· ∪ ·) ps qs,congrArg₂ (· + ·) pn qn⟩

theorem place_bounded (t : Tree V) (cs : List (Constraint V)) (w : ℕ) :
    (t.place cs).bounded w ↔ t.bounded w := by
  induction t generalizing cs with
  | single => rfl
  | attach p q hp hq => exact and_congr (hp _) (hq _)

theorem place_connected (t : Tree V) (cs : List (Constraint V)) (conn : t.connected) :
    (t.place cs).connected := by
  induction t generalizing cs with
  | single b => exact fun _ _ _ h _ => h
  | attach p q hp hq =>
    obtain ⟨cp,cq,both⟩ := (connected_iff p q).mp conn
    apply (connected_iff _ _).mpr
    refine ⟨hp _ cp,hq _ cq,?_⟩
    simpa only [(place_shape p _).1,(place_shape q _).1,
      (place_shape p _).2.1,(place_shape q _).2.1] using both

theorem localBag_correct (b : Finset V) (cs : List (Constraint V)) (z : V → Bool)
    (inside : ∀ c ∈ cs, c.vars ⊆ b) :
    (localBag b cs).holds z ↔ ∀ c ∈ cs, c.read z = true := by
  have agree (c : Constraint V) (hc : c ∈ cs) :
      c.read (rowExtension b (fun i => z i.val)) = c.read z := by
    apply congrArg c.test
    funext v
    simp only [rowExtension, dif_pos (inside c hc v.property)]
  change (fun i : b => z i.val) ∈
      univ.filter (fun a => cs.all (fun c => c.read (rowExtension b a))) ↔ _
  simp only [mem_filter,mem_univ,true_and,List.all_eq_true]
  exact forall_congr' (fun c => forall_congr' (fun hc => by rw [agree c hc]))

theorem place_correct (t : Tree V) (cs : List (Constraint V)) (z : V → Bool)
    (conn : t.connected) (cover : ∀ c ∈ cs, t.covers c.vars) :
    (t.place cs).holds z ↔ ∀ c ∈ cs, c.read z = true := by
  induction t generalizing cs with
  | single b =>
    apply localBag_correct
    intro c hc u hu
    obtain ⟨_,h,_⟩ := cover c hc u hu u hu
    exact h
  | attach p q hp hq =>
    obtain ⟨cp,cq,_⟩ := (connected_iff p q).mp conn
    have left (c) (hc : c ∈ leftPart p cs) : p.covers c.vars := by
      simp only [leftPart,List.mem_filter,decide_eq_true_eq] at hc
      exact covers_left p q conn c.vars (cover c hc.1) hc.2
    have right (c) (hc : c ∈ rightPart p cs) : q.covers c.vars := by
      simp only [rightPart,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not] at hc
      exact covers_right p q conn c.vars (cover c hc.1) hc.2
    change (p.place _).holds z ∧ (q.place _).holds z ↔ _
    rw [hp _ cp left,hq _ cq right]
    constructor
    · rintro ⟨hl,hr⟩ c hc
      by_cases test : c.vars ⊆ p.scope
      · exact hl c (by simp [leftPart,hc,test])
      · exact hr c (by simp [rightPart,hc,test])
    · intro h
      exact ⟨fun c hc => h c (List.mem_filter.mp hc).1,
        fun c hc => h c (List.mem_filter.mp hc).1⟩

end Tree
end Paper7.DNNF.OrdinaryTree

#print axioms Paper7.DNNF.OrdinaryTree.Tree.locate_contains
#print axioms Paper7.DNNF.OrdinaryTree.Tree.place_connected
#print axioms Paper7.DNNF.OrdinaryTree.Tree.place_correct
