import Paper7.WordMultiTapeComposition

/-! Injective tape and track placement for an ordinary finite-table machine.
Only the selected tracks are written. The simulator works on the existing
physical configuration; its input is not silently replaced by a new tape. -/
namespace Paper7.WordSimulation.MultiTape.Placement

structure Layout (a b : ℕ) where
  slot : Fin a→Fin b
  lookup : Fin b→Option (Fin a)
  lookup_slot (i : Fin a) : lookup (slot i)=some i
  slot_lookup (j : Fin b) (i : Fin a) : lookup j=some i→slot i=j

def Layout.prefix {a b : ℕ} (h : a≤b) : Layout a b where
  slot:=Fin.castLE h
  lookup:=fun j=>if hj:j.val<a then some ⟨j.val,hj⟩ else none
  lookup_slot:=by intro i;simp [i.isLt]
  slot_lookup:=by
    intro j i eq
    split at eq
    · simp only [Option.some.injEq] at eq
      exact Fin.ext (congrArg Fin.val eq).symm
    · cases eq

def Layout.refl (a : ℕ) : Layout a a := ⟨id,some,fun _=>rfl,by intro j i h;exact (Option.some.inj h).symm⟩

theorem Layout.injective (E : Layout a b) : Function.Injective E.slot := by
  intro i j eq
  have h:=congrArg E.lookup eq
  simpa only [E.lookup_slot,Option.some.injEq] using h

variable {q k K B A : ℕ}

def query (tapes : Layout k K) (tracks : Layout B A) (v : Query q K A→Bool) : Query q k B→Bool :=
  Sum.elim (v ∘ Sum.inl) (fun p=>v (.inr (tapes.slot p.1,tracks.slot p.2)))

def restrict (tapes : Layout k K) (tracks : Layout B A) (C : Config q K A) : Config q k B :=
  ⟨C.register,C.head ∘ tapes.slot,fun i z h=>C.tape (tapes.slot i) z (tracks.slot h)⟩

def action (tapes : Layout k K) (tracks : Layout B A) (v : Query q K A→Bool)
    (a : Action q k B) : Action q K A :=
  ⟨a.register,
    fun j h=>match tapes.lookup j,tracks.lookup h with
      | some i,some p=>a.write i p
      | _,_=>v (.inr (j,h)),
    fun j=>(tapes.lookup j).elim 1 a.move⟩

def machine (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B) : Machine q K A :=
  ⟨Vector.ofFn (fun i=>(M.table[code (query tapes tracks (decodeKey i))]).map
    (action tapes tracks (decodeKey i)))⟩

theorem query_read (tapes : Layout k K) (tracks : Layout B A) (C : Config q K A) :
    query tapes tracks (read C)=read (restrict tapes tracks C) := rfl

theorem fetched (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (C : Config q K A) :
    (machine tapes tracks M).table[code (read C)]=
      (M.table[code (read (restrict tapes tracks C))]).map (action tapes tracks (read C)) := by
  change (Vector.ofFn _)[(code (read C)).val]=_
  rw [Vector.getElem_ofFn]
  change (M.table[code (query tapes tracks (decodeKey (code (read C))))]).map
    (action tapes tracks (decodeKey (code (read C))))=_
  simp only [decode_code,query_read]

theorem restrict_action (tapes : Layout k K) (tracks : Layout B A)
    (C : Config q K A) (a : Action q k B) :
    restrict tapes tracks (applyAction (action tapes tracks (read C) a) C)=
      applyAction a (restrict tapes tracks C) := by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    simp [restrict,applyAction,action,tapes.lookup_slot]
  · funext i z h
    simp [restrict,applyAction,action,tapes.lookup_slot,tracks.lookup_slot]

theorem step_exact (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (C : Config q K A) :
    restrict tapes tracks (step (machine tapes tracks M) C)=step M (restrict tapes tracks C) := by
  cases eq:M.table[code (read (restrict tapes tracks C))] with
  | none=>
    have stop:(machine tapes tracks M).table[code (read C)]=none:=by
      simp only [fetched,eq,Option.map_none]
    rw [halted _ _ stop,halted _ _ eq]
  | some a=>
    unfold step result
    rw [fetched,eq]
    simp only [Option.map_some,Option.getD_some]
    exact restrict_action tapes tracks C a

theorem run_exact (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (C : Config q K A) (t : ℕ) :
    restrict tapes tracks (run (machine tapes tracks M) C t)=run M (restrict tapes tracks C) t := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [run,step_exact,ih,run]

theorem stopped_exact (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (C : Config q K A) :
    (machine tapes tracks M).table[code (read C)]=none↔
      M.table[code (read (restrict tapes tracks C))]=none := by
  simp only [fetched,Option.map_eq_none_iff]

theorem unused_tape (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (C : Config q K A) (j : Fin K) (unused : tapes.lookup j=none) :
    (step (machine tapes tracks M) C).head j=C.head j ∧
      (step (machine tapes tracks M) C).tape j=C.tape j := by
  cases eq:M.table[code (read (restrict tapes tracks C))] with
  | none=>
    have stop:(machine tapes tracks M).table[code (read C)]=none:=by
      simp only [fetched,eq,Option.map_none]
    rw [halted _ _ stop]
    exact ⟨rfl,rfl⟩
  | some a=>
    unfold step result
    rw [fetched,eq]
    simp only [Option.map_some,Option.getD_some]
    constructor
    · simp [applyAction,action,unused,displacement]
    · funext z h
      simp only [applyAction,action,unused]
      by_cases here:z=C.head j <;> simp [here,read]

theorem unused_track (tapes : Layout k K) (tracks : Layout B A) (M : Machine q k B)
    (C : Config q K A) (h : Fin A) (unused : tracks.lookup h=none) (j : Fin K) (z : ℤ) :
    (step (machine tapes tracks M) C).tape j z h=C.tape j z h := by
  cases eq:M.table[code (read (restrict tapes tracks C))] with
  | none=>
    have stop:(machine tapes tracks M).table[code (read C)]=none:=by
      simp only [fetched,eq,Option.map_none]
    rw [halted _ _ stop]
  | some a=>
    unfold step result
    rw [fetched,eq]
    simp only [Option.map_some,Option.getD_some,applyAction,action,unused]
    cases tapes.lookup j <;> by_cases here:z=C.head j <;> simp [here,read]

#print axioms run_exact
#print axioms stopped_exact
#print axioms unused_tape
#print axioms unused_track
end Paper7.WordSimulation.MultiTape.Placement
