import Paper7.CircuitLanguageTaggedCallee

/-! Start the original verifier after a real validity flag. The entry
step clears both tracks at the old origin, including the presence bit.
Thus the callee can also move left of its input without observing a tag. -/
namespace Paper7.CircuitLanguages.Preparation.TaggedCallee
open Relativized WordSimulation.MultiTape ReductionLanguages

def origin (i : Fin k) (j : Fin k) : ℤ := if j=i then 1 else 0

theorem shifted (b : Bool) (w : Word) (z : ℤ) (h : Fin 2) (pos : z≠0) :
    RawWriter.sourceCell (Fields.word (b::w)) z h=RawWriter.sourceCell (Fields.word w) (z-1) h := by
  cases z with
  | negSucc t => simp [RawWriter.sourceCell]
  | ofNat z =>
    cases z with
    | zero => contradiction
    | succ j =>
      have back : ((j+1:ℕ):ℤ)-1=(j:ℤ) := by omega
      change RawWriter.sourceCell _ ((j+1:ℕ):ℤ) _=RawWriter.sourceCell _ (((j+1:ℕ):ℤ)-1) _
      rw [back]
      simp [RawWriter.sourceCell,Fields.word,show ¬(j:ℤ)<0 by omega,show ¬(j:ℤ)+1<0 by omega]

theorem before (b : Bool) (w : Word) (z : ℤ) (h : Fin 2) :
    (if z=0 then false else RawWriter.sourceCell (Fields.word (b::w)) z h)=RawWriter.sourceCell (Fields.word w) (z-1) h := by
  by_cases zero : z=0
  · simp [zero,RawWriter.sourceCell]
  · simpa only [if_neg zero] using shifted b w z h zero

theorem flag_cell (D : Decider) (pos : 0<D.k) (w : Word) (b : Bool) :
    let C := (decider D pos).initial (Fields.word (b::w))
    read C (.inr (⟨0,pos⟩,1))=true ∧ read C (.inr (⟨0,pos⟩,0))=b := by
  change ((decider D pos).initial _).tape _ 0 1=true ∧ ((decider D pos).initial _).tape _ 0 0=b
  simp [source_cells,RawWriter.sourceCell,Fields.word]

theorem rejected (D : Decider) (pos : 0<D.k) (w : Word) :
    let A := decider D pos
    let C := A.initial (Fields.word (false::w))
    A.stopped C ∧ C.register A.accept=false := by
  let C := (decider D pos).initial (Fields.word (false::w))
  have zero : read C (.inl (Fin.last D.q))=false := rfl
  change (decider D pos).machine.table[code (read C)]=none ∧ false=false
  refine ⟨(table D pos C).trans ?_,rfl⟩
  have val : read C (.inr (⟨0,pos⟩,0))=false := (flag_cell D pos w false).2
  simp [command,zero,val]

theorem entered (D : Decider) (pos : 0<D.k) (w : Word) :
    let A := decider D pos
    let C := A.initial (Fields.word (true::w))
    step A.machine C=active (translated (origin ⟨0,pos⟩) (D.initial (Fields.word w))) := by
  let i : Fin D.k := ⟨0,pos⟩
  let C := (decider D pos).initial (Fields.word (true::w))
  have mark : read C (.inl (Fin.last D.q))=false := rfl
  have h := flag_cell D pos w true
  have yes : (decider D pos).machine.table[code (read C)]=some (enter D i (read C)) := by
    apply (table D pos C).trans
    have pr : read C (.inr (⟨0,pos⟩,1))=true := h.1
    have va : read C (.inr (⟨0,pos⟩,0))=true := h.2
    simp [command,mark,pr,va,i]
  have choose := congrArg (fun o : Option (Action (D.q+1) D.k 2) => o.getD (stationary (decodeKey (code (read C))))) yes
  change applyAction _ C=_
  rw [show result (decider D pos).machine (code (read C))=enter D i (read C) from choose]
  apply config_ext
  · rfl
  · funext j
    change (0:ℤ)+displacement (if j=i then 2 else 1)=0+origin i j
    by_cases eq : j=i <;> simp [origin,eq,displacement]
  · funext j z h
    change (if z=0 then (enter D i (read C)).write j h else C.tape j z h)=
      (D.initial (Fields.word w)).tape j (z-origin i j) h
    by_cases eq : j=i
    · subst j
      simpa [enter,origin,C,i,source_cells] using before true w z h
    · have away : j.val≠0 := fun e=>eq (Fin.ext e)
      simp [enter,origin,eq,C,WordSimulation.MultiTape.read,away,Decider.initial,
        WordSimulation.MultiTape.initial,initialCell,Decider.inputStart,seedValue]

end Paper7.CircuitLanguages.Preparation.TaggedCallee
#print axioms Paper7.CircuitLanguages.Preparation.TaggedCallee.entered
