import Paper7.DNNFNiceCompiler
import Paper7.DNNFBagHelly

/-! An ordinary finite rooted tree is built from singleton nodes by
attaching another arbitrary tree as the next child of the current root.
All tree edges, occurrences and their connecting paths remain explicit.
A node's bag holds a relation on its own named coordinates. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree
open Finset
open scoped Classical
variable {V:Type} [DecidableEq V]

structure Bag (V:Type) where
  vars : Finset V
  rows : Finset (vars→Bool)

def Bag.holds (b:Bag V) (z:V→Bool) : Prop := (fun i:b.vars=>z i.val)∈b.rows

inductive Tree (V:Type) where
  | single (label:Bag V)
  | attach (parent child:Tree V)

namespace Tree
def bag : Tree V→Finset V
  | .single b=>b.vars
  | .attach p _=>p.bag
def scope : Tree V→Finset V
  | .single b=>b.vars
  | .attach p t=>p.scope∪t.scope
def size : Tree V→ℕ
  | .single _=>1
  | .attach p t=>p.size+t.size
def holds : Tree V→(V→Bool)→Prop
  | .single b,z=>b.holds z
  | .attach p t,z=>p.holds z ∧ t.holds z
def bounded (w:ℕ) : Tree V→Prop
  | .single b=>b.vars.card≤w
  | .attach p t=>bounded w p ∧ bounded w t

def Vertex : Tree V→Type
  | .single _=>Unit
  | .attach p t=>Vertex p⊕Vertex t
def root : (t:Tree V)→t.Vertex
  | .single _=>()
  | .attach p _=>Sum.inl p.root
def atBag : (t:Tree V)→t.Vertex→Finset V
  | .single b,_=>b.vars
  | .attach p t,i=>Sum.elim p.atBag t.atBag i

omit [DecidableEq V] in
theorem root_bag (t:Tree V) : t.atBag t.root=t.bag := by induction t <;> simp_all [root,atBag,bag]

theorem scope_iff (t:Tree V) (v:V) : v∈t.scope ↔ ∃i,v∈t.atBag i := by
  induction t with
  | single b=>exact ⟨fun h=>⟨(),h⟩,fun ⟨_,h⟩=>h⟩
  | attach p t hp ht=>
    simp only [scope,mem_union,hp,ht]
    constructor
    · rintro (⟨i,h⟩|⟨j,h⟩)
      · exact ⟨Sum.inl i,h⟩
      · exact ⟨Sum.inr j,h⟩
    · rintro ⟨(i|j),h⟩
      · exact Or.inl ⟨i,h⟩
      · exact Or.inr ⟨j,h⟩

/-- The unique path either lies in one component or uses the newly
attached edge, passing through its two actual ends. -/
def pathIn (v:V) : (t:Tree V)→t.Vertex→t.Vertex→Prop
  | .single b,_,_=>v∈b.vars
  | .attach p _,.inl i,.inl j=>p.pathIn v i j
  | .attach _ t,.inr i,.inr j=>t.pathIn v i j
  | .attach p t,.inl i,.inr j=>p.pathIn v i p.root ∧ t.pathIn v t.root j
  | .attach p t,.inr i,.inl j=>t.pathIn v i t.root ∧ p.pathIn v p.root j

def connected (t:Tree V) := ∀v i j,v∈t.atBag i→v∈t.atBag j→t.pathIn v i j

omit [DecidableEq V] in
theorem ends (v:V) (t:Tree V) (i j:t.Vertex) (path:t.pathIn v i j) :
    v∈t.atBag i ∧ v∈t.atBag j := by
  induction t with
  | single=>exact ⟨path,path⟩
  | attach p t hp ht=>
    rcases i with i|i <;> rcases j with j|j
    · exact hp _ _ path
    · exact ⟨(hp _ _ path.1).1,(ht _ _ path.2).2⟩
    · exact ⟨(ht _ _ path.1).1,(hp _ _ path.2).2⟩
    · exact ht _ _ path

theorem connected_iff (p t:Tree V) :
    (attach p t).connected ↔ p.connected ∧ t.connected ∧ p.scope∩t.scope⊆p.bag∩t.bag := by
  constructor
  · intro ok
    refine ⟨fun v i j h h'=>ok v (.inl i) (.inl j) h h',fun v i j h h'=>ok v (.inr i) (.inr j) h h',?_⟩
    intro v hv;obtain ⟨a,b⟩:=mem_inter.mp hv
    obtain ⟨i,hi⟩:=(scope_iff p v).mp a
    obtain ⟨j,hj⟩:=(scope_iff t v).mp b
    have path:=ok v (.inl i) (.inr j) hi hj
    exact mem_inter.mpr ⟨root_bag p ▸ (ends v p _ _ path.1).2,root_bag t ▸ (ends v t _ _ path.2).1⟩
  · rintro ⟨hp,ht,bound⟩ v i j hi hj
    rcases i with i|i <;> rcases j with j|j
    · exact hp _ _ _ hi hj
    · have meet:=mem_inter.mp (bound (mem_inter.mpr ⟨(scope_iff p v).mpr ⟨i,hi⟩,(scope_iff t v).mpr ⟨j,hj⟩⟩))
      exact ⟨hp v _ _ hi (root_bag p ▸ meet.1),ht v _ _ (root_bag t ▸ meet.2) hj⟩
    · have meet:=mem_inter.mp (bound (mem_inter.mpr ⟨(scope_iff p v).mpr ⟨j,hj⟩,(scope_iff t v).mpr ⟨i,hi⟩⟩))
      exact ⟨ht v _ _ hi (root_bag t ▸ meet.2),hp v _ _ (root_bag p ▸ meet.1) hj⟩
    · exact ht _ _ _ hi hj

omit [DecidableEq V] in
theorem width_root (t:Tree V) (w:ℕ) (h:t.bounded w) : t.bag.card≤w := by
  induction t with
  | single=>exact h
  | attach p t hp _=>exact hp h.1

end Tree
end Paper7.DNNF.OrdinaryTree
#print axioms Paper7.DNNF.OrdinaryTree.Tree.connected_iff
