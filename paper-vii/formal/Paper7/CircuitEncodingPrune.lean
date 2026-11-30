import Paper7.CircuitEncodingSource

/-! Dead-record elimination with actual gate deletion. Propagate a finite
vector of wanted registers backwards, and build a table containing only
the retained records, together with the new addresses of demanded gates. -/

namespace Paper7.CircuitEncoding
open SharedCircuit
variable {I J : Type} {n m : ℕ}

def Op.route (g : Op I n) (f : ∀i,i∈g.parents → Wire J m) : Op J m :=
  match g with
  | .constant b => .constant b
  | .unary op i => .unary op (f i (by simp [parents]))
  | .binary op i j => .binary op (f i (by simp [parents])) (f j (by simp [parents]))

theorem Op.routed (g : Op I n) (f : ∀i,i∈g.parents → Wire J m) (next : Wire J m→Bool) (old : Wire I n→Bool)
    (agree : ∀i mem,next (f i mem)=old i) : (g.route f).apply next=g.apply old := by
  cases g with
  | constant b => rfl
  | unary op i => exact congrArg op (agree i _)
  | binary op i j => simp only [route,apply,agree]

def register (v : Wire I n) (j : Fin n) : Bool :=
  match v with
  | .inl _ => false
  | .inr i => decide (i=j)

theorem register_iff (v : Wire I n) (j : Fin n) : register v j=true ↔ v=.inr j := by
  cases v <;> simp [register]

def reads (g : Op I n) (j : Fin n) := g.parents.any (fun v => register v j)

theorem reads_iff (g : Op I n) (j : Fin n) : reads g j=true ↔ Sum.inr j∈g.parents := by
  simp only [reads,List.any_eq_true,register_iff]
  exact ⟨fun ⟨_,m,rfl⟩ => m,fun m => ⟨_,m,rfl⟩⟩

def prior (g : Op I n) (need : Fin (n+1)→Bool) : Vector Bool n :=
  Vector.ofFn (fun i => need i.succ || (need 0 && reads g i))

theorem prior_get (g : Op I n) (need : Fin (n+1)→Bool) (i : Fin n) :
    (prior g need).get i=(need i.succ || (need 0 && reads g i)) := by
  change (Vector.ofFn _)[i.val]=_
  simp only [Vector.getElem_ofFn]

theorem prior_keeps (g : Op I n) (need : Fin (n+1)→Bool) (i : Fin n) (h : need i.succ=true) :
    (prior g need).get i=true := by simp [prior_get,h]

theorem prior_parent (g : Op I n) (need : Fin (n+1)→Bool) (active : need 0=true) (i : Fin n)
    (mem : Sum.inr i∈g.parents) : (prior g need).get i=true := by
  rw [prior_get,active]
  have yes : reads g i=true := (reads_iff g i).mpr mem
  simp [yes]

structure Trimmed (I : Type) (need : Fin n→Bool) where
  count : ℕ
  table : Program (Op I) count
  lookup : ∀i,need i=true → Fin count

def parent (g : Op I n) (need : Fin (n+1)→Bool) (active : need 0=true)
    (old : Trimmed I (prior g need).get) (a : Wire I n) (mem : a∈g.parents) : Wire I old.count :=
  match a with
  | .inl i => .inl i
  | .inr j => .inr (old.lookup j (prior_parent g need active j mem))

def prune : {n : ℕ} → Program (Op I) n → (need : Fin n→Bool) → Trimmed I need
  | _,.empty,_ => ⟨0,.empty,fun i => i.elim0⟩
  | _,.push p g,need =>
    let old := prune p (prior g need).get
    if h : need 0=true then
      ⟨old.count+1,.push old.table (g.route (parent g need h old)),
        fun i => Fin.cases (fun _ => 0) (fun j mem => (old.lookup j (prior_keeps g need j mem)).succ) i⟩
    else
      ⟨old.count,old.table,fun i => Fin.cases (fun mem => False.elim (h mem))
        (fun j mem => old.lookup j (prior_keeps g need j mem)) i⟩

theorem prune_count (p : Program (Op I) n) (need : Fin n→Bool) : (prune p need).count≤n := by
  induction p with
  | empty => rfl
  | push p g ih =>
    have upper := ih (prior g need).get
    simp only [prune]
    split <;> dsimp only <;> omega

def Trimmed.value {need : Fin n→Bool} (t : Trimmed I need) (x : I→Bool) (i : Fin n) (h : need i=true) :=
  t.table.run (Op.value x) (t.lookup i h)

theorem prune_value (p : Program (Op I) n) (need : Fin n→Bool) (x : I→Bool) (i : Fin n) (live : need i=true) :
    (prune p need).value x i live=p.run (Op.value x) i := by
  induction p with
  | empty => exact i.elim0
  | push p g ih =>
    let old := prune p (prior g need).get
    have prev (j) (yes : (prior g need).get j=true) :
        old.table.run (Op.value x) (old.lookup j yes)=p.run (Op.value x) j := ih _ j yes
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i live
    · rw [prune,dif_pos h]
      apply Op.routed
      intro a mem
      cases a with
      | inl a => rfl
      | inr j => exact prev j (prior_parent g need h j mem)
    · by_cases h0 : need 0=true
      · rw [prune,dif_pos h0]
        exact prev j (prior_keeps g need j h)
      · rw [prune,dif_neg h0]
        exact prev j (prior_keeps g need j h)

def wanted (out : Wire I n) (i : Fin n) := register out i

def pruned : Circuit I → Circuit I
  | ⟨_,p,.inl i⟩ =>
    let t := prune p (wanted (.inl i))
    ⟨t.count,t.table,.inl i⟩
  | ⟨_,p,.inr j⟩ =>
    let t := prune p (wanted (.inr j : Wire I _))
    ⟨t.count,t.table,.inr (t.lookup j (by simp [wanted,register]))⟩

theorem pruned_exact (c : Circuit I) (x : I→Bool) :
    (pruned c).gates≤c.gates ∧ (pruned c).eval x=c.eval x := by
  rcases c with ⟨n,p,o⟩
  cases o with
  | inl i => exact ⟨prune_count _ _,rfl⟩
  | inr j => exact ⟨prune_count _ _,prune_value p _ x j _⟩

end Paper7.CircuitEncoding
#print axioms Paper7.CircuitEncoding.pruned_exact
