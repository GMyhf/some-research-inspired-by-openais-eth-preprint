import Paper7.DNNFEmbedding

/-! Two independently indexed shared circuits can be concatenated and
connected by a single binary root. All old uses keep one shared gate.
An AND is decomposable whenever its two actual root scopes are disjoint. -/

namespace Paper7.DNNF
namespace Join
variable {V:Type} {g h:ℕ}
abbrev Place (g h:ℕ) := (Fin g⊕Fin h)⊕Fin 1

def code (g h:ℕ) : Place g h≃Fin ((g+h)+1) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 1))).trans finSumFinEquiv

def L (i:Fin g) : Place g h := .inl (.inl i)
def R (j:Fin h) : Place g h := .inl (.inr j)
def last (g h:ℕ) : Place g h := .inr 0

def node (A:DAG V g) (B:DAG V h) (op:Bool) : Place g h→Gate V (Place g h)
  | .inl (.inl i) => (A.node i).rename (fun j => L (down i j))
  | .inl (.inr i) => (B.node i).rename (fun j => R (down i j))
  | .inr _ => .branch op (pair (L A.root) (R B.root))

theorem earlier (A:DAG V g) (B:DAG V h) (op:Bool) (i:Place g h) (tag:Bool) (f:Bool→Place g h)
    (eq:node A B op i=.branch tag f) (b:Bool) : ((code g h) (f b)).val<((code g h) i).val := by
  rcases i with (i|i)|z
  · cases q:A.node i with
    | lit | const => simp [node,Gate.rename,q] at eq
    | branch t c =>
      simp only [node,q,Gate.rename,Gate.branch.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact (c b).isLt
  · cases q:B.node i with
    | lit | const => simp [node,Gate.rename,q] at eq
    | branch t c =>
      simp only [node,q,Gate.rename,Gate.branch.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact Nat.add_lt_add_left (c b).isLt g
  · simp only [node,Gate.branch.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    cases b
    · change A.root.val<g+h+z.val; have := A.root.isLt; omega
    · change g+B.root.val<g+h+z.val; have := B.root.isLt; omega

def table (A:DAG V g) (B:DAG V h) (op:Bool) : GateTable V (Place g h) (g+h+1) :=
  ⟨code g h,node A B op,earlier A B op,last g h⟩

def leftEmbedding (A:DAG V g) (B:DAG V h) (op:Bool) : Embedding A (table A B op) := ⟨L,fun _ => rfl⟩
def rightEmbedding (A:DAG V g) (B:DAG V h) (op:Bool) : Embedding B (table A B op) := ⟨R,fun _ => rfl⟩
def join (A:DAG V g) (B:DAG V h) (op:Bool) := (table A B op).dag

theorem root_sem (A:DAG V g) (B:DAG V h) (op:Bool) (z:V→Bool) :
    (join A B op).sem z (join A B op).root ↔
      if op then A.sem z A.root ∧ B.sem z B.root else A.sem z A.root ∨ B.sem z B.root := by
  let T := table A B op
  have l := (leftEmbedding A B op).sem A.root z
  have r := (rightEmbedding A B op).sem B.root z
  change T.dag.sem z (T.code (last g h)) ↔ _
  rw [T.sem_at]
  change (Gate.branch op (pair ((leftEmbedding A B op).addr A.root) ((rightEmbedding A B op).addr B.root))).sem z
    (fun x => (table A B op).dag.sem z ((table A B op).code x)) ↔ _
  cases op <;> simp only [sem_or_pair,sem_and_pair,l,r,Bool.false_eq_true,if_false,if_true]

theorem root_scope [DecidableEq V] (A:DAG V g) (B:DAG V h) (op:Bool) :
    (join A B op).scope (join A B op).root=A.scope A.root∪B.scope B.root := by
  let T := table A B op
  change T.dag.scope (T.code (last g h))=_
  rw [T.scope_at]
  exact congrArg₂ (fun a b : Finset V => a∪b) ((leftEmbedding A B op).scope A.root) ((rightEmbedding A B op).scope B.root)

theorem decomp [DecidableEq V] (A:DAG V g) (B:DAG V h) (op:Bool) (a:A.Decomp) (b:B.Decomp)
    (d:op=true→Disjoint (A.scope A.root) (B.scope B.root)) : (join A B op).Decomp := by
  apply (table A B op).decomp
  intro i f eq
  rcases i with (i|i)|i
  · exact (leftEmbedding A B op).and_disjoint a i f eq
  · exact (rightEmbedding A B op).and_disjoint b i f eq
  · change Gate.branch op (pair (L A.root) (R B.root))=.branch true f at eq
    simp only [Gate.branch.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ((leftEmbedding A B true).scope A.root) ▸ ((rightEmbedding A B true).scope B.root) ▸ d rfl

end Join
end Paper7.DNNF

#print axioms Paper7.DNNF.Join.decomp
