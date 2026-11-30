import Paper7.FinitePrecisionPublicPathsWidths

/-! Materialized reverse topological scan. An original wire owns one
position of a fixed vector throughout the scan. A live operation
performs at most two indexed parent updates; a dead operation performs
none. The global state retains the already processed results. -/

namespace Paper7.NumericalPrecision.PublicPaths
open SharedCircuit BinaryTrace
variable {I : Type} {n N : ℕ}

@[simp] theorem joined_none (a : Option ℕ) : joined a none=a := by cases a <;> rfl

@[simp] theorem joined_twice (a b : Option ℕ) : joined (joined a b) b=joined a b := by
  cases a <;> cases b <;> simp [joined]

abbrev Bank (N : ℕ) := Vector (Option ℕ) N

def touch (st : Bank N) (i : Fin N) (r : ℕ) : Bank N :=
  st.set i.val (joined (st.get i) (some r)) i.isLt

theorem touch_get (st : Bank N) (i j : Fin N) (r : ℕ) :
    (touch st i r).get j=if i=j then joined (st.get i) (some r) else st.get j := by
  change (st.set i.val (joined (st.get i) (some r)) i.isLt)[j.val]=_
  rw [Vector.getElem_set]
  by_cases h : i=j
  · subst j; simp
  · have hn : i.val≠j.val := fun e => h (Fin.ext e)
    simp only [hn,if_false,h]
    rfl

def notify (g : Op I n) (place : Fin n→Fin N) (st : Bank N) : Option ℕ → Bank N × ℕ
  | none => (st,0)
  | some b =>
    match g with
    | .input _ | .constant _ => (st,0)
    | .ring _ i j => (touch (touch st (place i) b) (place j) b,2)
    | .shift i s => (touch st (place i) (s+b),1)

theorem notify_cost (g : Op I n) (place : Fin n→Fin N) (st : Bank N) (d : Option ℕ) :
    (notify g place st d).2≤2 := by cases d <;> cases g <;> simp [notify]

theorem notify_read (g : Op I n) (place : Fin n→Fin N) (inj : Function.Injective place)
    (st : Bank N) (d : Option ℕ) (u : Fin n) :
    (notify g place st d).1.get (place u)=joined (st.get (place u)) (addLive (edge g u) d) := by
  cases d with
  | none => cases g <;> simp [notify,edge,addLive]
  | some b =>
    cases g with
    | input i | constant z => simp [notify,edge,addLive]
    | ring op i j =>
      by_cases h : i=u <;> by_cases k : j=u <;>
        simp_all [notify,edge,addLive,touch_get,inj.eq_iff,eq_comm]
    | shift i s =>
      by_cases h : i=u <;> simp_all [notify,edge,addLive,touch_get,inj.eq_iff,eq_comm]

theorem notify_outside (g : Op I n) (place : Fin n→Fin N) (st : Bank N) (d : Option ℕ)
    (j : Fin N) (outside : ∀i,place i≠j) : (notify g place st d).1.get j=st.get j := by
  cases d <;> cases g <;> simp [notify,touch_get,outside]

structure Pass (N : ℕ) where
  bank : Bank N
  visits : ℕ
  updates : ℕ

def scan : {n : ℕ} → Program (Op I) n → (Fin n→Fin N) → Bank N → Pass N
  | _,.empty,_,st => ⟨st,0,0⟩
  | _,.push p g,place,st =>
    let latest := st.get (place 0)
    let step := notify g (place∘Fin.succ) st latest
    let rest := scan p (place∘Fin.succ) step.1
    ⟨rest.bank,rest.visits+1,rest.updates+step.2⟩

theorem scan_cost (p : Program (Op I) n) (place : Fin n→Fin N) (st : Bank N) :
    (scan p place st).visits=n ∧ (scan p place st).updates≤2*n := by
  induction p generalizing st with
  | empty => exact ⟨rfl,le_rfl⟩
  | push p g ih =>
    let nudge := notify g (place∘Fin.succ) st (st.get (place 0))
    obtain ⟨visits,updates⟩ := ih (place∘Fin.succ) nudge.1
    have two : nudge.2≤2 := notify_cost .. 
    exact ⟨congrArg (·+1) visits,by change (scan p (place∘Fin.succ) nudge.1).updates+nudge.2≤_; omega⟩

theorem scan_outside (p : Program (Op I) n) (place : Fin n→Fin N) (st : Bank N) (j : Fin N)
    (outside : ∀i,place i≠j) : (scan p place st).bank.get j=st.get j := by
  induction p generalizing st with
  | empty => rfl
  | push p g ih =>
    let step := notify g (place∘Fin.succ) st (st.get (place 0))
    have avoid : ∀i,(place∘Fin.succ) i≠j := fun i => outside i.succ
    exact (ih (place∘Fin.succ) step.1 avoid).trans (notify_outside g _ _ _ j avoid)

theorem scan_read (p : Program (Op I) n) (place : Fin n→Fin N) (inj : Function.Injective place)
    (st : Bank N) (u : Fin n) :
    (scan p place st).bank.get (place u)=sweep p (fun i => st.get (place i)) u := by
  induction p generalizing st with
  | empty => exact u.elim0
  | push p g ih =>
    let step := notify g (place∘Fin.succ) st (st.get (place 0))
    have ip := inj.comp (Fin.succ_injective _)
    have next (i) : step.1.get (place i.succ)=transfer g (fun j => st.get (place j)) i :=
      notify_read g _ ip _ _ i
    refine Fin.cases ?_ (fun i => ?_) u
    · have avoid : ∀i,(place∘Fin.succ) i≠place 0 := fun i h => Fin.succ_ne_zero i (inj h)
      exact (scan_outside p _ step.1 _ avoid).trans (notify_outside g _ _ _ _ avoid)
    · exact (ih (place∘Fin.succ) ip step.1 i).trans (congrArg (fun f => sweep p f i) (funext next))

def measured (p : Program (Op I) n) (out : Fin n) : Pass n := scan p id (Vector.ofFn (seed out))

theorem measured_exact (p : Program (Op I) n) (out : Fin n) :
    (∀i,(measured p out).bank.get i=longest p out i) ∧
      (measured p out).visits=n ∧ (measured p out).updates≤2*n := by
  refine ⟨fun i => ?_,scan_cost ..⟩
  have exact := scan_read p id Function.injective_id (Vector.ofFn (seed out)) i
  have init : (fun i : Fin n => (Vector.ofFn (seed out)).get (id i))=seed out := by
    funext j
    change (Vector.ofFn (seed out))[j.val]=seed out j
    simp only [Vector.getElem_ofFn]
  exact exact.trans (congrArg (fun f => sweep p f i) init)

end Paper7.NumericalPrecision.PublicPaths

#print axioms Paper7.NumericalPrecision.PublicPaths.measured_exact
