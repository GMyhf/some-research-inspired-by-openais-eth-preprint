import Paper7.NormalBarrierQuotientWalshFiles

/-! A unary stage counter controls repeated runs of the same physical
three-tape routine. Each active step executes its original transition. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Repeat
open WordSimulation.MultiTape Files

abbrev Counter := ℤ → Fin 4 → Bool
def frame (active : Bool) (C : Config q 3 4) (p : ℤ) (marks : Counter) : Config (q+1) 4 4 :=
  ⟨Fin.snoc C.register active,Fin.snoc C.head p,Fin.snoc C.tape marks⟩
def localRead (v : Query (q+1) 4 4 → Bool) : Query q 3 4 → Bool :=
  Sum.elim (fun i => v (.inl i.castSucc)) (fun j => v (.inr (j.1.castSucc,j.2)))

theorem restrict (active : Bool) (C : Config q 3 4) (p : ℤ) (marks : Counter) :
    localRead (read (frame active C p marks)) = read C := by
  funext i
  rcases i with i | ⟨i,k⟩ <;> simp [localRead,WordSimulation.MultiTape.read,frame]

def emit (a : Action q 3 4) (active : Bool) (glyph : Fin 4 → Bool) (d : Fin 3) : Action (q+1) 4 4 :=
  ⟨Fin.snoc a.register active,Fin.snoc a.write glyph,Fin.snoc a.move d⟩
def reset (r : Fin q → Bool) (v : Query q 3 4 → Bool) : Action q 3 4 :=
  { stationary v with register := r }
def dispatch (m : Routine) (active : Bool) (inputs : Query m.q 3 4 → Bool) (token : Fin 4 → Bool) :
    Option (Action (m.q+1) 4 4) :=
  if active then
    match m.machine.table[code inputs] with
    | some a => some (emit a true token 1)
    | none => some (emit (reset m.entry_ inputs) false token 2)
  else if token 2 then some (emit (reset m.entry_ inputs) true token 1) else none
def control (m : Routine) (v : Query (m.q+1) 4 4 → Bool) : Option (Action (m.q+1) 4 4) :=
  dispatch m (v (.inl (Fin.last m.q))) (localRead v) (fun h => v (.inr (Fin.last 3,h)))
def device (m : Routine) : Machine (m.q+1) 4 4 :=
  ⟨Vector.ofFn (fun i => control m (decodeKey i))⟩
def fetch (M : Machine q k B) (C : Config q k B) : Option (Action q k B) :=
  M.table[(code (read C)).val]'(code (read C)).isLt
theorem lookup_table (P : (Query q k B → Bool) → Option (Action q k B)) (C : Config q k B) :
    fetch ⟨Vector.ofFn (fun i => P (decodeKey i))⟩ C = P (read C) := by
  unfold fetch
  rw [Vector.getElem_ofFn]
  exact congrArg P (decode_code (read C))
theorem step_from {M : Machine q k B} {C : Config q k B} {a : Action q k B} (h : fetch M C = some a) :
    step M C = applyAction a C := by
  change applyAction ((fetch M C).getD _) C = _
  rw [h]; rfl

theorem command (m : Routine) (active : Bool) (C : Config m.q 3 4) (p : ℤ) (ts : Counter) :
    fetch (device m) (frame active C p ts) = dispatch m active (read C) (ts p) := by
  rw [device,lookup_table,control,restrict]
  have status : read (frame active C p ts) (.inl (Fin.last m.q)) = active := by
    simp only [WordSimulation.MultiTape.read,Sum.elim_inl,frame,Fin.snoc_last]
  have word_ : (fun h => read (frame active C p ts) (.inr (Fin.last 3,h))) = ts p := by
    funext h
    simp only [WordSimulation.MultiTape.read,Sum.elim_inr,frame,Fin.snoc_last]
  rw [status,word_]

theorem act (a : Action q 3 4) (b c : Bool) (p : ℤ) (ts : Counter) (d : Fin 3) (C : Config q 3 4) :
    applyAction (emit a b (ts p) d) (frame c C p ts) =
      frame b (applyAction a C) (p+displacement d) ts := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp only [frame,applyAction,emit,Fin.snoc_last,Fin.snoc_castSucc]
  · funext i z k
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [frame,applyAction,emit,Fin.snoc_last]
      by_cases at_ : z=p <;> simp [at_]
    · simp only [frame,applyAction,emit,Fin.snoc_castSucc]

theorem reset_ok (m : Routine) (C : Config m.q 3 4) :
    applyAction (reset m.entry_ (read C)) C = ⟨m.entry_,C.head,C.tape⟩ := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i; simp [reset,stationary,displacement]
  · funext i z k
    by_cases at_ : z=C.head i <;> simp [reset,stationary,WordSimulation.MultiTape.read,at_]

theorem active_step (m : Routine) (C : Config m.q 3 4) (p : ℤ) (ts : Counter)
    (go : m.machine.table[code (read C)] ≠ none) :
    step (device m) (frame true C p ts) = frame true (step m.machine C) p ts := by
  cases eq_ : m.machine.table[code (read C)] with
  | none => contradiction
  | some a =>
    have inst : fetch (device m) (frame true C p ts) = some (emit a true (ts p) 1) := by
      rw [command,dispatch,eq_]; rfl
    have local_ : fetch m.machine C = some a := eq_
    rw [step_from inst,step_from local_,act]
    simp [displacement]

theorem enter (m : Routine) (s : Layout) (p : ℤ) (ts : Counter) (yes : ts p 2 = true) :
    step (device m) (frame false (media s m.entry_) p ts) =
      frame true (media s m.entry_) p ts := by
  have inst : fetch (device m) (frame false (media s m.entry_) p ts) =
      some (emit (reset m.entry_ (read (media s m.entry_))) true (ts p) 1) := by
    rw [command,dispatch]; simp [yes]
  rw [step_from inst,act,reset_ok]
  change frame true (media s m.entry_) (p+0) ts = _
  rw [add_zero]

theorem leave (m : Routine) (s : Layout) (p : ℤ) (ts : Counter)
    (halt : m.machine.table[code (read (media s m.exit_))] = none) :
    step (device m) (frame true (media s m.exit_) p ts) =
      frame false (media s m.entry_) (p+1) ts := by
  have inst : fetch (device m) (frame true (media s m.exit_) p ts) =
      some (emit (reset m.entry_ (read (media s m.exit_))) false (ts p) 2) := by
    rw [command,dispatch,halt]; rfl
  rw [step_from inst,act,reset_ok]
  rfl

theorem active_run (m : Routine) (C : Config m.q 3 4) (p : ℤ) (ts : Counter) (n : ℕ)
    (on_ : ∀ j < n, m.machine.table[code (read (run m.machine C j))] ≠ none) :
    run (device m) (frame true C p ts) n = frame true (run m.machine C n) p ts := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run,ih (fun j hj => on_ j (by omega)),active_step m _ p ts (on_ n (by omega)),run]

theorem one (m : Routine) (s d : Layout) (price : ℕ) (p : ℤ) (ts : Counter)
    (ticket : ts p 2 = true) (worker : Runs m s d price) :
    ∃ t ≤ price+2, run (device m) (frame false (media s m.entry_) p ts) t =
      frame false (media d m.entry_) (p+1) ts := by
  obtain ⟨t,ht,all_,halt⟩ := worker
  obtain ⟨j,le,earlier,_,same⟩ := Sequential.earliest m.machine (media s m.entry_) t (by rw [all_]; exact halt)
  have work := active_run m (media s m.entry_) p ts j earlier
  rw [same,all_] at work
  refine ⟨1+j+1,by omega,?_⟩
  rw [run,Sequential.run_add]
  change step _ (run _ (step (device m) (frame false (media s m.entry_) p ts)) j) = _
  rw [enter m s p ts ticket,work,leave m d p ts halt]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Repeat

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Repeat.one
