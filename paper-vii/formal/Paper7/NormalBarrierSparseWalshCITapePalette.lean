import Paper7.NormalBarrierQuotientWalshSingleInput

/-! Independent, fixed permutations of each tape's four tracks change
the physical wiring of a transition table without changing its clock.
This puts a result bit and its occupied marker on one standard tape. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TapePalette
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Wiring (k B : ℕ) := Fin k→Equiv.Perm (Fin B)
def frame (p : Wiring k B) (C : Config q k B) : Config q k B :=
  ⟨C.register,C.head,fun i z b=>C.tape i z (p i b)⟩
def probe (p : Wiring k B) (v : Query q k B→Bool) : Query q k B→Bool :=
  Sum.elim (v ∘ Sum.inl) (fun ⟨i,h⟩=>v (.inr (i,(p i).symm h)))
def action (p : Wiring k B) (a : Action q k B) : Action q k B :=
  ⟨a.register,fun i j=>a.write i (p i j),a.move⟩
def wire (p : Wiring k B) (M : Machine q k B) : Machine q k B :=
  ⟨Vector.ofFn (fun i=>(M.table[WordSimulation.MultiTape.code (probe p (decodeKey i))]).map (action p))⟩

theorem readable (p : Wiring k B) (C : Config q k B) : probe p (read (frame p C))=read C := by
  funext a;rcases a with i|⟨i,b⟩
  · rfl
  · change C.tape i (C.head i) (p i ((p i).symm b))=_
    rw [Equiv.apply_symm_apply];rfl

theorem fetch (p : Wiring k B) (M : Machine q k B) (C : Config q k B) :
    (wire p M).table[WordSimulation.MultiTape.code (read (frame p C))]=(M.table[WordSimulation.MultiTape.code (read C)]).map (action p) := by
  change (Vector.ofFn _)[(WordSimulation.MultiTape.code (read (frame p C))).val]=_
  rw [Vector.getElem_ofFn]
  change (M.table.get (WordSimulation.MultiTape.code (probe p (decodeKey (WordSimulation.MultiTape.code (read (frame p C))))))).map _=_
  rw [decode_code,readable];rfl

theorem stop (p : Wiring k B) (M : Machine q k B) (C : Config q k B) :
    (wire p M).table[WordSimulation.MultiTape.code (read (frame p C))]=none ↔ M.table[WordSimulation.MultiTape.code (read C)]=none := by
  rw [fetch,Option.map_eq_none_iff]

theorem one (p : Wiring k B) (M : Machine q k B) (C : Config q k B) :
    step (wire p M) (frame p C)=frame p (step M C) := by
  cases eq : M.table[WordSimulation.MultiTape.code (read C)] with
  | none=>rw [halted _ _ ((stop p M C).2 eq),halted _ _ eq]
  | some a=>unfold step result;rw [fetch,eq];rfl

theorem trace (p : Wiring k B) (M : Machine q k B) (C : Config q k B) (t : ℕ) :
    run (wire p M) (frame p C) t=frame p (run M C t) := by
  induction t with | zero=>rfl | succ t ih=>rw [run,ih,one,run]

theorem raw (p : Wiring k (b*2)) (control : Fin q→Bool) (x : Input)
    (source : ∀i:Fin k,i.val=0→p i=Equiv.refl _) :
    frame p (TrackPairs.raw control x)=TrackPairs.raw control x := by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,rfl,?_⟩
  funext i z h
  by_cases test : 0≤z ∧ z.toNat<x.1 ∧ i.val=0
  · simp only [TrackPairs.raw,dif_pos test,source i test.2.2,Equiv.refl_apply]
  · simp only [TrackPairs.raw,dif_neg test]

theorem media_injective {b : ℕ} (positive_ : 0<b) : Function.Injective (@TrackPairs.media q k b) := by
  intro C E eq
  apply Config.mk.injEq .. |>.mpr
  refine ⟨congrArg (fun L:Config q (k*b) 2=>L.register) eq,?_,?_⟩
  · funext i
    have h:=congrArg (fun L=>L.head (TrackPairs.index i (⟨0,positive_⟩:Fin b))) eq
    simpa only [TrackPairs.media,TrackPairs.coordinates_index] using h
  · funext i z h
    let u:=TrackPairs.coordinates h
    have got:=congrArg (fun L=>L.tape (TrackPairs.index i u.1) z u.2) eq
    simpa only [TrackPairs.media,TrackPairs.coordinates_index,u,TrackPairs.index_coordinates] using got

end Paper7.NormalBarrier.SparseWalshCI.TapePalette
#print axioms Paper7.NormalBarrier.SparseWalshCI.TapePalette.trace

