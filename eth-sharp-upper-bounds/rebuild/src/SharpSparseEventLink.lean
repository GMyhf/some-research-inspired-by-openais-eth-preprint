import SharpSparseWalk
import SharpSparseTraceSemantics

namespace ETHSharpOuter.SparseDfs
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (mask size)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.MainSparse (Form)

abbrev SparseTree := Paper7.MainSparse.Tree

def stackFile {V : Type} (node : SparseTree V→Word) : List (SparseTree V) → Word
  | [] => []
  | t::ts => pair (node t) (stackFile node ts)

def logicalFile {V : Type} (static : Word) (node : SparseTree V→Word) (w : ℕ)
    (s : List (SparseTree V)×ℕ) : Word :=
  stateFile static (stackFile node s.1) (mask w s.2)

def halts {V : Type} (s : List (SparseTree V)×ℕ) : Bool := s.1.isEmpty

private theorem pair_len (x y : Word) : (pair x y).length = 2*x.length+y.length+1 := by
  change (Fields.unary x.length++(x++y)).length=_
  rw [List.length_append,List.length_append,ResidueSegments.unary_length]
  omega

theorem stack_len {V : Type} (node : SparseTree V→Word) (qs : List (SparseTree V)) (C : ℕ)
    (local_ : ∀ t∈qs,(node t).length≤C) :
    (stackFile node qs).length ≤ qs.length*(2*C+1) := by
  induction qs with
  | nil => simp [stackFile]
  | cons t qs ih =>
    obtain hm := local_ t (by simp)
    have rem := ih (fun u hu=>local_ u (List.mem_cons_of_mem _ hu))
    simp only [stackFile,pair_len,List.length_cons]
    rw [Nat.succ_mul qs.length (2*C+1)]
    omega

theorem state_space {V : Type} (static : Word) (node : SparseTree V→Word) (w : ℕ)
    (s : List (SparseTree V)×ℕ) (distances : SparseTree V→ℕ) (C D : ℕ)
    (local_ : ∀ t∈s.1,(node t).length≤C) (stackSafe : LegalFuel D (s.1.map distances)) :
    (logicalFile static node w s).length ≤ 2*static.length+2*(D+2)*(2*C+1)+w+2 := by
  have l := stack_len node s.1 C local_
  have q := fuel_stack_bound D _ stackSafe
  rw [List.length_map] at q
  have top := l.trans (Nat.mul_le_mul_right _ q)
  unfold logicalFile stateFile
  simp only [pair_len,size]
  rw [Nat.mul_assoc 2 (D+2)]
  omega

def branchPacket {V : Type} (static : Word) (node : SparseTree V→Word) (w : ℕ)
    (l r : SparseTree V) (tail : List (SparseTree V)) (acc : ℕ) : BranchEvent :=
  ⟨node l,node r,static,stackFile node tail,mask w acc⟩

def leafPacket {V : Type} (static : Word) (node : SparseTree V→Word) (request : Form V→Word)
    (cost : Form V→ℕ) (w : ℕ) (f : Form V) (tail : List (SparseTree V)) (acc : ℕ) : LeafEvent :=
  ⟨request f,static,stackFile node tail,⟨w,acc,cost f⟩⟩

inductive Linked {V : Type} (static : Word) (node : SparseTree V→Word) (request : Form V→Word)
    (cost : Form V→ℕ) (w : ℕ) : List (SparseTree V)×ℕ → List (SparseTree V)×ℕ → Event → Prop
  | fork (l r : SparseTree V) (tail : List (SparseTree V)) (acc : ℕ) :
    Linked static node request cost w (.branch l r::tail,acc) (l::r::tail,acc)
      (.inl (branchPacket static node w l r tail acc))
  | leaf (f : Form V) (tail : List (SparseTree V)) (acc : ℕ) :
    Linked static node request cost w (.leaf f::tail,acc) (tail,acc+cost f)
      (.inr (leafPacket static node request cost w f tail acc))

theorem linked_semantics {V : Type} {static : Word} {node : SparseTree V→Word}
    {request : Form V→Word} {cost : Form V→ℕ} {w : ℕ} {x y e}
    (valid : Linked static node request cost w x y e) :
    LogicalStep cost x y ∧ e.result = halts y :: logicalFile static node w y := by
  cases valid with
  | fork l r tail acc =>
    exact ⟨LogicalStep.fork l r tail acc,rfl⟩
  | leaf f tail acc =>
    refine ⟨LogicalStep.pop f tail acc,?_⟩
    have check : decide ((stackFile node tail).length=0) = tail.isEmpty := by
      cases tail with
      | nil => rfl
      | cons l ls => simp only [stackFile,pair_len,List.isEmpty_cons]; exact decide_eq_false (by omega)
    simp only [Event.result,Sum.elim_inr,leafPacket,LeafEvent.output,halts,logicalFile,check]
    rw [show mask w ((acc+cost f)%2^w)= mask w (acc+cost f) from Paper7.NativeBinary.low_mod _ _]

#print axioms state_space
#print axioms linked_semantics
end ETHSharpOuter.SparseDfs

