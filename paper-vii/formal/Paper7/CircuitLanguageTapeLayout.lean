import Paper7.CircuitLanguageOrdinaryPrinter

/-! Reserve fresh work tapes for the called short-language machine.
Its input head uses the actual tape printed and rewound by the caller.
All remaining callee heads use initially blank physical tapes. -/
namespace Paper7.CircuitLanguages.Preparation
open Relativized Counter WordSimulation.MultiTape Placement ReductionLanguages

def injectLayout (f : Fin k→Fin K) (inj : Function.Injective f) : Layout k K where
  slot := f
  lookup j := (List.finRange k).find? (fun i => decide (f i=j))
  lookup_slot i := by
    cases eq : (List.finRange k).find? (fun v => decide (f v=f i)) with
    | none => exact False.elim (by simpa using List.find?_eq_none.mp eq i (List.mem_finRange i))
    | some j =>
      have hit := List.find?_some (p:=fun v => decide (f v=f i)) eq
      exact congrArg some (inj (of_decide_eq_true hit))
  slot_lookup j i eq := of_decide_eq_true (List.find?_some (p:=fun v => decide (f v=j)) eq)

def leftLayout (k r : ℕ) := Layout.prefix (show k≤k+r by omega)

def slot (out : Fin k) (i : Fin r) : Fin (k+r) := if i.val=0 then out.castAdd r else Fin.natAdd k i

theorem slot_injective (out : Fin k) : Function.Injective (slot (r:=r) out) := by
  intro i j h
  have eq := congrArg Fin.val h
  by_cases zi : i.val=0 <;> by_cases zj : j.val=0 <;> simp [slot,zi,zj] at eq
  all_goals apply Fin.ext;omega

def rightLayout (out : Fin k) (r : ℕ) := injectLayout (slot (r:=r) out) (slot_injective out)

def extended (D : Decider) (r : ℕ) : Decider :=
  ⟨D.q,D.k+r,Placement.machine (leftLayout D.k r) (Layout.refl 2) D.machine,D.control,D.accept⟩

theorem extended_start (D : Decider) (r : ℕ) (x : Input) :
    restrict (leftLayout D.k r) (Layout.refl 2) ((extended D r).initial x)=D.initial x := rfl

theorem source_cells (D : Decider) (x : Input) (j : Fin D.k) (z : ℤ) (b : Fin 2) :
    (D.initial x).tape j z b=if j.val=0 then RawWriter.sourceCell x z b else false := by
  by_cases base : j.val=0
  · simp [Decider.initial,WordSimulation.MultiTape.initial,initialCell,Decider.inputStart,RawWriter.sourceCell,seedValue,base]
    split_ifs <;> simp_all
  · simp [Decider.initial,WordSimulation.MultiTape.initial,initialCell,Decider.inputStart,seedValue,base]

theorem blank_preserved (T : Layout k K) (M : WordSimulation.MultiTape.Machine q k 2) (C : Config q K 2)
    (t : ℕ) (j : Fin K) (unused : T.lookup j=none) :
    let R := run (Placement.machine T (Layout.refl 2) M) C t
    R.head j=C.head j ∧ R.tape j=C.tape j := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    have step_ := unused_tape T (Layout.refl 2) M (run (Placement.machine T (Layout.refl 2) M) C t) j unused
    exact ⟨step_.1.trans ih.1,step_.2.trans ih.2⟩

theorem extra_blank (D : Decider) (r : ℕ) (x : Input) (t : ℕ) (j : Fin r) (positive : 0<D.k) :
    let C := run (extended D r).machine ((extended D r).initial x) t
    C.head (Fin.natAdd D.k j)=0 ∧ ∀z b,C.tape (Fin.natAdd D.k j) z b=false := by
  have outside : (leftLayout D.k r).lookup (Fin.natAdd D.k j)=none := by
    simp [leftLayout,Layout.prefix]
  have h := blank_preserved _ D.machine ((extended D r).initial x) t _ outside
  refine ⟨h.1,fun z b => ?_⟩
  change (run (Placement.machine (leftLayout D.k r) (Layout.refl 2) D.machine) ((extended D r).initial x) t).tape (Fin.natAdd D.k j) z b=false
  rw [h.2,source_cells,if_neg]
  simp;omega

end Paper7.CircuitLanguages.Preparation
#print axioms Paper7.CircuitLanguages.Preparation.extra_blank
