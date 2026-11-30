import Paper7.DNNFSemiringDAG

/-! Correct support and syntactic decomposability at every original
shared gate. Existential witnesses are then projected inside the
compiled DNNF, preserving size. -/

noncomputable section
namespace Paper7.DNNF.Positive
open Local
variable {V W R:Type} [DecidableEq V] [DecidableEq W] [CommSemiring R] {n b:ℕ}

structure Noncancelling (R:Type) [CommSemiring R] : Prop where
  add_zero : ∀a b:R,a+b=0 ↔ a=0 ∧ b=0
  mul_zero : ∀a b:R,a*b=0 ↔ a=0 ∨ b=0

variable (P:Program V R n) (hw:∀i,(P.node i).leafWidth≤b)

theorem atom_node (i:Fin n) {s f} (eq:P.node i=.atom s f) :
    (table P hw).node (.inr i)=.branch false (fun _ => (embed P hw i).addr (piece (P.node i)).dag.root) := by
  simp [table,cell,eq,embed]

theorem op_node (i:Fin n) {t c} (eq:P.node i=.op t c) :
    (table P hw).node (.inr i)=.branch t (fun b => .inr (down i (c b))) := by simp [table,cell,eq]

def topscope (i:Fin n) := (table P hw).dag.scope ((table P hw).code (.inr i))
def topval (x:V→Bool) (i:Fin n) := (table P hw).dag.sem x ((table P hw).code (.inr i))

theorem correct_scope (i:Fin n) : topscope P hw i=P.scope i := by
  rw [topscope,(table P hw).scope_at,Program.scope.eq_1]
  cases eq:P.node i with
  | atom s f =>
    rw [atom_node P hw i eq]
    simp only [Gate.scope,Finset.union_self,(embed P hw i).scope]
    change (piece (P.node i)).scope=s
    rw [eq]; exact leaf_scope s f
  | op tag c =>
    rw [op_node P hw i eq]
    exact congrArg₂ (fun a b : Finset V => a∪b) (correct_scope (down i (c false))) (correct_scope (down i (c true)))
termination_by i.val
decreasing_by all_goals exact (c _).isLt

theorem correct_sem (nc:Noncancelling R) (x:V→Bool) (i:Fin n) : topval P hw x i ↔ P.val x i≠0 := by
  rw [topval,(table P hw).sem_at,Program.val.eq_1]
  cases eq:P.node i with
  | atom s f =>
    rw [atom_node P hw i eq]
    simp only [Gate.sem,exists_const,(embed P hw i).sem]
    change (piece (P.node i)).sem x ↔ f (fun v => x v.val)≠0
    rw [eq]; exact leaf_sem s f x
  | op t c =>
    rw [op_node P hw i eq]
    have l := correct_sem nc x (down i (c false))
    have r := correct_sem nc x (down i (c true))
    cases t
    · change (∃b:Bool,topval P hw x (down i (c b))) ↔ _+_≠0
      simp only [Bool.exists_bool,ne_eq,nc.add_zero,not_and_or,l,r]
    · change (∀b:Bool,topval P hw x (down i (c b))) ↔ _*_≠0
      simp only [Bool.forall_bool,ne_eq,nc.mul_zero,not_or,l,r]
termination_by i.val
decreasing_by all_goals exact (c _).isLt

theorem compiled_decomp (sep:P.Separate) : (table P hw).dag.Decomp := by
  apply (table P hw).decomp
  intro a f eq
  rcases a with ⟨i,k⟩|i
  · by_cases h:k.val<(piece (P.node i)).size
    · exact (embed P hw i).and_disjoint (piece_decomp _) ⟨k.val,h⟩ f eq
    · change cell P hw (.inl (i,k))=.branch true f at eq
      simp only [cell,dif_neg h] at eq; cases eq
  · cases h:P.node i with
    | atom s leaf => rw [atom_node P hw i h] at eq; cases eq
    | op t c =>
      rw [op_node P hw i h] at eq
      simp only [Gate.branch.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      change Disjoint (topscope P hw (down i (c false))) (topscope P hw (down i (c true)))
      rw [correct_scope,correct_scope]; exact sep i c h

include hw in
theorem compile (nc:Noncancelling R) (sep:P.Separate) :
    ∃C:DAG V (n*cap b+n),C.Decomp ∧ ∀x,C.sem x C.root ↔ P.val x P.root≠0 :=
  ⟨(table P hw).dag,compiled_decomp P hw sep,fun x => correct_sem P hw nc x _⟩

theorem project_support (Q:Program (V⊕W) R n) (small:∀i,(Q.node i).leafWidth≤b)
    (nc:Noncancelling R) (sep:Q.Separate) :
    ∃C:DAG V (n*cap b+n),C.Decomp ∧ ∀x,C.sem x C.root ↔ ∃y:W→Bool,Q.val (Sum.elim x y) Q.root≠0 := by
  obtain ⟨D,hd,sem⟩ := compile Q small nc sep
  exact ⟨D.project,D.project_decomp hd,fun x => (D.project_sem hd _ x).trans (exists_congr (fun y => sem (Sum.elim x y)))⟩

end Paper7.DNNF.Positive

#print axioms Paper7.DNNF.Positive.project_support
