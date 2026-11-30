import Paper7.DNNFJoining

/-! Every arbitrary table on b named independent bits has a concrete
decomposable binary circuit of exactly 6·2^b−5 gates. Each branch
chooses a literal of the next variable and the rest of the support
excludes that variable. -/

noncomputable section
namespace Paper7.DNNF.Local
open Join
variable {V:Type} [DecidableEq V]

structure Object (V:Type) where
  size : ℕ
  dag : DAG V size

def constant (b:Bool) : Object V := ⟨1,⟨fun _ => .const b,0⟩⟩
def literal (v:V) (b:Bool) : Object V := ⟨1,⟨fun _ => .lit v b,0⟩⟩
def link (op:Bool) (l r:Object V) : Object V := ⟨l.size+r.size+1,join l.dag r.dag op⟩
def Object.scope (D:Object V) := D.dag.scope D.dag.root
def Object.sem (D:Object V) (x:V→Bool) := D.dag.sem x D.dag.root

@[simp] theorem const_scope (b:Bool) : (constant (V := V) b).scope=∅ := by
  rw [Object.scope,DAG.scope.eq_1]; rfl
@[simp] theorem lit_scope (i:V) (b:Bool) : (literal i b).scope={i} := by rw [Object.scope,DAG.scope.eq_1]; rfl
omit [DecidableEq V] in
@[simp] theorem const_sem (b:Bool) (x:V→Bool) : (constant b).sem x ↔ b=true := by rw [Object.sem,DAG.sem.eq_1]; rfl
omit [DecidableEq V] in
@[simp] theorem lit_sem (i:V) (b:Bool) (x:V→Bool) : (literal i b).sem x ↔ x i=b := by rw [Object.sem,DAG.sem.eq_1]; rfl
@[simp] theorem const_decomp (b:Bool) : (constant (V := V) b).dag.Decomp := fun _ _ h => by cases h
@[simp] theorem lit_decomp (i:V) (b:Bool) : (literal i b).dag.Decomp := fun _ _ h => by cases h
@[simp] theorem link_scope (l r:Object V) (op:Bool) : (link op l r).scope=l.scope∪r.scope := root_scope _ _ _
omit [DecidableEq V] in
@[simp] theorem link_sem (l r:Object V) (op:Bool) (x:V→Bool) :
    (link op l r).sem x ↔ if op then l.sem x ∧ r.sem x else l.sem x ∨ r.sem x := root_sem _ _ _ _

def fix (v:V) (b:Bool) (x:V→Bool) (j:V) := if j=v then b else x j
def chosen (vs:List V) (x:V→Bool) (j:V) := if j∈vs then x j else false

def shannon : List V→((V→Bool)→Prop)→Object V
  | [],P => constant (@decide (P (fun _ => false)) (Classical.propDecidable _))
  | v::vs,P => link false
      (link true (literal v false) (shannon vs (fun x => P (fix v false x))))
      (link true (literal v true) (shannon vs (fun x => P (fix v true x))))

theorem size (vs:List V) (P:(V→Bool)→Prop) : (shannon vs P).size+5=6*2^vs.length := by
  induction vs generalizing P with
  | nil => rfl
  | cons v vs ih =>
    have lo := ih (fun x => P (fix v false x)); have hi := ih (fun x => P (fix v true x))
    simp only [shannon,link,literal,List.length_cons,pow_succ] at *
    omega

theorem scope (vs:List V) (P:(V→Bool)→Prop) : (shannon vs P).scope=vs.toFinset := by
  induction vs generalizing P with
  | nil => simp [shannon]
  | cons v vs ih => simp [shannon,ih]

theorem chosen_cons (vs:List V) (x:V→Bool) (v:V) : fix v (x v) (chosen vs x)=chosen (v::vs) x := by
  funext j; by_cases h:j=v <;> simp [fix,chosen,h]

theorem semantics (vs:List V) (P:(V→Bool)→Prop) (x:V→Bool) :
    (shannon vs P).sem x ↔ P (chosen vs x) := by
  induction vs generalizing P with
  | nil =>
    have same : chosen [] x=(fun _ => false) := by funext j; simp [chosen]
    simp [shannon,same]
  | cons v vs ih =>
    rw [←chosen_cons vs x v]
    cases h:x v <;> simp [shannon,ih,h]

theorem decomp (vs:List V) (uniq:vs.Nodup) (P:(V→Bool)→Prop) : (shannon vs P).dag.Decomp := by
  induction vs generalizing P with
  | nil => simp [shannon]
  | cons v vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp uniq
    have child (b:Bool) : (link true (literal v b) (shannon vs (fun x => P (fix v b x)))).dag.Decomp := by
      apply Join.decomp _ _ _ (lit_decomp _ _) (ih tail _)
      intro _
      change Disjoint (literal v b).scope (shannon vs _).scope
      simp [scope,fresh]
    exact Join.decomp _ _ false (child false) (child true) (by intro h; cases h)

def leaf {R:Type*} [Zero R] (s:Finset V) (f:(s→Bool)→R) : Object V :=
  shannon s.toList (fun x => f (fun v => x v.val)≠0)

theorem leaf_sem {R:Type*} [Zero R] (s:Finset V) (f:(s→Bool)→R) (x:V→Bool) :
    (leaf s f).sem x ↔ f (fun v => x v.val)≠0 := by
  rw [leaf,semantics]
  have e : (fun v:s => chosen s.toList x v.val)=(fun v:s => x v.val) := by
    funext v; simp [chosen,v.property]
  rw [e]

theorem leaf_scope {R:Type*} [Zero R] (s:Finset V) (f:(s→Bool)→R) : (leaf s f).scope=s := by simp [leaf,scope]
theorem leaf_decomp {R:Type*} [Zero R] (s:Finset V) (f:(s→Bool)→R) : (leaf s f).dag.Decomp := decomp _ s.nodup_toList _
theorem leaf_size {R:Type*} [Zero R] (s:Finset V) (f:(s→Bool)→R) : (leaf s f).size+5=6*2^s.card := by
  simpa only [Finset.length_toList] using size s.toList (fun x => f (fun v => x v.val)≠0)

end Paper7.DNNF.Local

#print axioms Paper7.DNNF.Local.leaf_sem
#print axioms Paper7.DNNF.Local.leaf_decomp
