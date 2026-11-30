import Paper7.DNNFNiceScope

/-! Gate-preserving embeddings preserve the actual evaluation, scope,
and decomposability at each embedded gate, even when its target DAG
has additional gates and shared uses. -/

namespace Paper7.DNNF
variable {V A I J:Type} {g N:ℕ}

def Gate.rename (f:I→J) : Gate V I→Gate V J
  | .lit v b => .lit v b
  | .const b => .const b
  | .branch op c => .branch op (f ∘ c)

theorem Gate.rename_sem (f:I→J) (x:V→Bool) (P:J→Prop) (t:Gate V I) :
    (t.rename f).sem x P ↔ t.sem x (P ∘ f) := by
  cases t with
  | lit | const => rfl
  | branch op c => cases op <;> rfl

theorem Gate.rename_scope [DecidableEq V] (f:I→J) (U:J→Finset V) (t:Gate V I) :
    (t.rename f).scope U=t.scope (U ∘ f) := by cases t <;> rfl

theorem Gate.sem_congr (x:V→Bool) (t:Gate V I) {P Q:I→Prop} (h:∀i,P i↔Q i) :
    t.sem x P ↔ t.sem x Q := by
  cases t with
  | lit | const => rfl
  | branch op c => cases op; exact exists_congr (fun b => h (c b)); exact forall_congr' (fun b => h (c b))

structure Embedding (D:DAG V g) (P:GateTable V A N) where
  addr : Fin g→A
  node : ∀i,P.node (addr i)=(D.node i).rename (fun j => addr (down i j))

theorem Embedding.sem {D:DAG V g} {P:GateTable V A N} (E:Embedding D P) (i:Fin g) (x:V→Bool) :
    P.dag.sem x (P.code (E.addr i)) ↔ D.sem x i := by
  rw [P.sem_at,E.node,Gate.rename_sem,DAG.sem.eq_1 D x i]
  exact Gate.sem_congr _ _ (fun j => E.sem (down i j) x)
termination_by i.val
decreasing_by exact j.isLt

theorem Embedding.scope [DecidableEq V] {D:DAG V g} {P:GateTable V A N} (E:Embedding D P) (i:Fin g) :
    P.dag.scope (P.code (E.addr i))=D.scope i := by
  rw [P.scope_at,E.node,Gate.rename_scope,DAG.scope.eq_1 D i]
  congr 1
  funext j
  exact E.scope (down i j)
termination_by i.val
decreasing_by exact j.isLt

theorem Embedding.and_disjoint [DecidableEq V] {D:DAG V g} {P:GateTable V A N} (E:Embedding D P)
    (hd:D.Decomp) (i:Fin g) (f:Bool→A) (eq:P.node (E.addr i)=.branch true f) :
    Disjoint (P.dag.scope (P.code (f false))) (P.dag.scope (P.code (f true))) := by
  rw [E.node] at eq
  cases e:D.node i with
  | lit | const => simp [e,Gate.rename] at eq
  | branch op c =>
    simp only [e,Gate.rename,Gate.branch.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    simpa only [Function.comp_apply,E.scope] using hd i c e

end Paper7.DNNF

#print axioms Paper7.DNNF.Embedding.and_disjoint
