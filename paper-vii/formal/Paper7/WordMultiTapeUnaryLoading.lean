import Paper7.WordMultiTapeUnaryLoader

/-! Starting at zero on finite unary input tracks, the loader really
halts with all requested counter positions and a preserved empty output.
Every counter moves at unit speed in parallel. -/
namespace Paper7.WordSimulation.MultiTape.UnaryLoader

theorem switch (ns : Fin k→ℕ) (j : ℕ) :
    instruction (read (after (b := b) ns j))=
      if ∀i,ns i≤j then none else some (slide (read (after (b := b) ns j))) := by
  unfold instruction
  rw [show read (after (b := b) ns j) (.inl 0)=true from rfl,if_pos rfl]
  simp only [signal,decide_eq_false_iff_not,Nat.not_lt]

theorem at_rest (ns : Fin k→ℕ) (j : ℕ) (h : ∀i,ns i≤j) : after (b := b) ns j=after ns (j+1) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,rfl⟩
  funext i
  refine Fin.lastCases ?_ (fun t=>?_) i
  · simp
  · simp [h t]
    have :=h t;omega

theorem one (ns : Fin k→ℕ) (j : ℕ) : step (machine k b) (after ns j)=after ns (j+1) := by
  cases all_ : decide (∀i,ns i≤j) with
  | true=>
    have h:=of_decide_eq_true all_
    have stop : (machine k b).table[code (read (after ns j))]=none:=by rw [fetched,switch,if_pos h]
    exact (MultiTape.halted _ _ stop).trans (at_rest ns j h)
  | false=>
    have h:=of_decide_eq_false all_
    change applyAction (((machine k b).table[code (read (after ns j))]).getD _) _=_
    rw [fetched,switch,if_neg h]
    exact movement ns j

theorem loaded (ns : Fin k→ℕ) (j : ℕ) : run (machine k b) (raw ns) (1+j)=after ns j := by
  induction j with
  | zero=>exact mark_origins ns
  | succ j ih=>change step _ (run _ _ (1+j))=_;rw [ih,one]

theorem terminated (ns : Fin k→ℕ) (j : ℕ) (h : ∀i,ns i≤j) :
    (machine k b).table[code (read (run (machine k b) (raw ns) (1+j)))]=none := by
  simp only [loaded,fetched,switch,if_pos h]

def lower (b : ℕ) : Placement.Layout (b+1) (b+2) := .prefix (Nat.le_succ _)
def identity (k : ℕ) : Placement.Layout (k+1) (k+1) := .refl _

theorem substate (A : CounterCode.Compiler Q Z q b) (P : CounterCode.Program Q Z k) (p : Q) (ns : Fin k→ℕ) (n : ℕ)
    (enough : ∀i,ns i≤n) (blank : A.write A.blank=fun _=>false) :
    Placement.restrict (identity k) (lower b) (Sequential.transfer (A.control.put p) (after (b := b+1) ns n))=
      CounterCode.frame A P ⟨p,ns,[]⟩ := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · change Fin.lastCases (motive := fun _=>ℤ) 0 (fun i : Fin k=>(min (ns i) n:ℕ))=Fin.lastCases 0 (fun i=>(ns i:ℤ))
    congr 1
    funext i
    rw [Nat.min_eq_left (enough i)]
  · funext i z h
    have low : (lower b).slot h=h.castSucc:=rfl
    refine Fin.lastCases ?_ (fun j=>?_) i
    · change tapes ns true (Fin.last k) z ((lower b).slot h)=_
      rw [low]
      have no : Streaming.sym A.blank [] z=A.blank:=by simp [Streaming.sym]
      simp [tapes,CounterCode.physical,CounterCode.driver,no,blank]
    · change tapes ns true j.castSucc z ((lower b).slot h)=_
      rw [low]
      simp [tapes,CounterCode.physical,CounterCode.driver,CounterCode.marks,CounterCode.origin]

end Paper7.WordSimulation.MultiTape.UnaryLoader
#print axioms Paper7.WordSimulation.MultiTape.UnaryLoader.loaded
#print axioms Paper7.WordSimulation.MultiTape.UnaryLoader.substate
