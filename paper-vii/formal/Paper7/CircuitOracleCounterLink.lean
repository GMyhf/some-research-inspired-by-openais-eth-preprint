import Paper7.CircuitOracleCounterRun

/-! Linking finite counter programs preserves every tape. Only the first
program's stopping instruction becomes a one-step transfer to the second
program. The original input and the written query prefix persist. -/
namespace Paper7.CircuitLanguages.Relativized.Counter

def relabel (f : Fin p→Fin q) (s : State r p) : State r q :=
  ⟨f s.pc,s.input,s.counter,s.reversed⟩

def route (f : Fin p→Fin q) : Event r p→Event r q
  | .stop => .stop
  | .ask no yes => .ask (f no) (f yes)
  | .move e => .move ⟨f e.dest,e.input,e.counter,e.emit⟩

def link (a : Code r p) (b : Code r q) : Code r (p+q) :=
  ⟨a.first.castAdd q,Fin.natAdd p b.accepting,fun pc sn => Fin.addCases
    (fun i => match a.fetch i sn with
      | .stop => .move ⟨Fin.natAdd p b.first,.stay,fun _ => .stay,none⟩
      | op => route (Fin.castAdd q) op)
    (fun j => route (Fin.natAdd p) (b.fetch j sn)) pc⟩

def enter (q : Fin k) (s : State r p) : State r k := ⟨q,s.input,s.counter,s.reversed⟩

theorem add_steps (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) (n m : ℕ) :
    steps c x A s (n+m)=steps c x A (steps c x A s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg (tick c x A) ih

theorem stopped_steps (c : Code r p) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p)
    (halt : c.fetch s.pc (snapshot x s)=.stop) (n : ℕ) : steps c x A s n=s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [steps,ih,tick,halt]

theorem left_fetch (a : Code r p) (b : Code r q) (i : Fin p) (sn : Snap r) :
    (link a b).fetch (i.castAdd q) sn=match a.fetch i sn with
      | .stop => .move ⟨Fin.natAdd p b.first,.stay,fun _ => .stay,none⟩
      | op => route (Fin.castAdd q) op := by simp [link]

theorem right_fetch (a : Code r p) (b : Code r q) (j : Fin q) (sn : Snap r) :
    (link a b).fetch (Fin.natAdd p j) sn=route (Fin.natAdd p) (b.fetch j sn) := by simp [link]

theorem left_active (a : Code r p) (b : Code r q) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p)
    (more : a.fetch s.pc (snapshot x s)≠.stop) :
    tick (link a b) x A (relabel (Fin.castAdd q) s)=relabel (Fin.castAdd q) (tick a x A s) := by
  simp only [tick,show (relabel (Fin.castAdd q) s).pc=s.pc.castAdd q from rfl,
    show snapshot x (relabel (Fin.castAdd q) s)=snapshot x s from rfl,left_fetch]
  cases op : a.fetch s.pc (snapshot x s) with
  | stop => contradiction
  | move => rfl
  | ask => cases v : A s.reversed.reverse <;> simp [route,relabel,v]

theorem left_transfer (a : Code r p) (b : Code r q) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p)
    (halt : a.fetch s.pc (snapshot x s)=.stop) :
    tick (link a b) x A (relabel (Fin.castAdd q) s)=relabel (Fin.natAdd p) (enter b.first s) := by
  simp only [tick,show (relabel (Fin.castAdd q) s).pc=s.pc.castAdd q from rfl,
    show snapshot x (relabel (Fin.castAdd q) s)=snapshot x s from rfl,left_fetch,halt]
  simp [edit,Move.int,Move.code,WordSimulation.MultiTape.displacement,Move.nat,emit,relabel,enter]

theorem right_active (a : Code r p) (b : Code r q) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r q) :
    tick (link a b) x A (relabel (Fin.natAdd p) s)=relabel (Fin.natAdd p) (tick b x A s) := by
  simp only [tick,show (relabel (Fin.natAdd p) s).pc=Fin.natAdd p s.pc from rfl,
    show snapshot x (relabel (Fin.natAdd p) s)=snapshot x s from rfl,right_fetch]
  cases op : b.fetch s.pc (snapshot x s) with
  | stop | move => rfl
  | ask => cases v : A s.reversed.reverse <;> simp [route,relabel,v]

theorem right_steps (a : Code r p) (b : Code r q) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r q) (n : ℕ) :
    steps (link a b) x A (relabel (Fin.natAdd p) s) n=relabel (Fin.natAdd p) (steps b x A s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [steps,ih,right_active];rfl

theorem crossover (a : Code r p) (b : Code r q) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p)
    (n : ℕ) (halt : let t := steps a x A s n; a.fetch t.pc (snapshot x t)=.stop) :
    ∃v≤n+1, steps (link a b) x A (relabel (Fin.castAdd q) s) v=
      relabel (Fin.natAdd p) (enter b.first (steps a x A s n)) := by
  induction n generalizing s with
  | zero => exact ⟨1,by omega,left_transfer _ _ _ _ _ halt⟩
  | succ n ih =>
    by_cases now : a.fetch s.pc (snapshot x s)=.stop
    · rw [stopped_steps _ _ _ _ now]
      exact ⟨1,by omega,left_transfer _ _ _ _ _ now⟩
    · have next : steps a x A s (n+1)=steps a x A (tick a x A s) n := by
        rw [Nat.add_comm n 1,add_steps];rfl
      rw [next] at halt ⊢
      obtain ⟨v,budget,arrived⟩ := ih (tick a x A s) halt
      refine ⟨1+v,by omega,?_⟩
      rw [add_steps]
      simp only [steps]
      rw [left_active _ _ _ _ _ now,arrived]

end Paper7.CircuitLanguages.Relativized.Counter
#print axioms Paper7.CircuitLanguages.Relativized.Counter.crossover
