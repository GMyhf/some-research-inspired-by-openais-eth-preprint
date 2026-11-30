import Paper7.WilliamsIKWProtocolHistory
import Paper7.WilliamsIKWProtocolHistoryLanguage
import Paper7.WilliamsIKWAdvice

/-! NEXP circuit containment supplies a small honest history circuit for
every accepted input to any EXP machine. Restricting the public-length board
fixes the unary time exponent and the original input while leaving all
history addresses free. -/
noncomputable section
namespace Paper7.WilliamsIKW.HistoryFile
open WilliamsHierarchy WilliamsTableau CircuitLanguages ReductionLanguages CircuitEncoding NativeDfsControl.Files

def width (p : Program) (I : Instance) : ℕ := (Request.head I).length + WilliamsLex.span p I
theorem width_eq (p : Program) (I : Instance) :
    width p I = 4*I.exponent+2*I.x.length+lanes p+5 := by
  simp only [width, Request.head, NativeDfsLeaf.Product.pair_size, tally, List.length_replicate,
    List.length_nil, WilliamsLex.span, addrWidth, Instance.h, Instance.d]; omega

theorem honest_boards (collapse : smallCircuits) (D : Decider) :
    ∃a d : ℕ, ∀I : Instance, ∃C : Circuit (Fin (WilliamsLex.span (History.program D) I)),
      C.gates ≤ width (History.program D) I+a*(width (History.program D) I+1)^d ∧
      (∀y, C.eval y=true ↔ acceptedBit I y) ∧
      ((History.program D).acceptsWithin (Fields.word I.x) I.T →
        Valid (Fields.word I.x) (decodeTable I.time_room C.eval)) := by
  let p := History.program D
  obtain ⟨L, ne, address_⟩ := address_language p
  obtain ⟨a,d,small⟩ := collapse L (ne_nexp L ne)
  refine ⟨a,d,?_⟩; intro I
  let H := Request.head I
  obtain ⟨B, budget, correct⟩ := small (width p I)
  let C := CircuitWilliams.restrictInstance H.get B
  have eligible (y : Fin (WilliamsLex.span p I) → Bool) : C.eval y=true ↔ acceptedBit I y := by
    have hdr : Fields.word (input I y) = ⟨width p I, Fin.append H.get y⟩ := Universal.fixed_word H y
    have v := (CircuitWilliams.restricted H.get B).2 y
    exact (iff_of_eq (congrArg (·=true) v)).trans ((correct _).trans ((hdr ▸ address_ I y)))
  have eq_ : C.eval = History.union p (Fields.word I.x) I.time_room := by
    funext y; apply Bool.eq_iff_iff.mpr
    exact (eligible y).trans (by unfold History.union; simp only [decide_eq_true_eq]; rfl)
  refine ⟨C, ?_, eligible, ?_⟩
  · rw [(CircuitWilliams.restricted H.get B).1]
    exact Nat.add_le_add (Nat.le_add_right ..) budget
  · intro accepted
    obtain ⟨_, law⟩ := WilliamsTableau.complete p (Fields.word I.x) I.exponent
    obtain ⟨w, ok⟩ := law.mpr accepted
    rw [eq_]
    exact History.union_valid (D:=D) (fit:=I.time_room) (w:=w) ok

def exponent (a d n : ℕ) := (a+1)*(n+1)^(d+1)
theorem input_fits (a d n : ℕ) : n ≤ exponent a d n := by
  have power : n+1 ≤ (n+1)^(d+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  exact (Nat.le_succ n).trans (power.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
theorem time_fits (a d n : ℕ) : a*(n+1)^d ≤ exponent a d n := by
  apply Nat.mul_le_mul (Nat.le_succ _)
  exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
def instance_ (a d : ℕ) (x : Input) : Instance :=
  ⟨exponent a d x.1, Fields.bits x, [], by
    change (List.ofFn x.2).length ≤ _
    rw [List.length_ofFn]
    exact (input_fits a d _).trans Nat.lt_two_pow_self.le⟩

theorem for_exp (collapse : smallCircuits) {L : Language} (D : Decider) (a d : ℕ)
    (dec : DecidesWithin D L (fun n=>2^(a*(n+1)^d))) :
    ∃A e : ℕ, ∀x : Input,
      let p := History.program D
      let I := instance_ a d x
      (p.acceptsWithin x I.T ↔ L x) ∧
      ∃C : Circuit (Fin (WilliamsLex.span p I)), C.gates ≤ A*(x.1+1)^e ∧
        (L x → Valid x (decodeTable I.time_room C.eval)) := by
  let p := History.program D
  obtain ⟨b,k,boards⟩ := honest_boards collapse D
  let W := fun n => 4*exponent a d n+2*n+lanes p+5
  let P := fun n => W n+b*(W n+1)^k
  have fee : PolyBound P := by
    unfold P W exponent
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.pow | apply PolyBound.mul | apply PolyBound.add
  obtain ⟨A,e,pay⟩ := fee; refine ⟨A,e,?_⟩
  intro x; let I := instance_ a d x
  have dec_ : p.acceptsWithin x I.T ↔ L x := largerClock p L _ (Program.deterministic_decides D L _ dec) x I.T
    (Nat.pow_le_pow_right Nat.zero_lt_two (time_fits a d x.1))
  obtain ⟨C, price, _, honest⟩ := boards I
  have dim : width p I = W x.1 := by rw [width_eq]; simp [W, I, instance_, Fields.bits]
  have cost : C.gates ≤ P x.1 := by simpa only [P, ←dim] using price
  refine ⟨dec_, C, cost.trans (pay x.1), ?_⟩
  intro yes
  have input_eq : Fields.word I.x=x := Fields.word_bits x
  have atInput := (congrArg (fun z => p.acceptsWithin z I.T) input_eq).mpr (dec_.mpr yes)
  exact (congrArg (fun z => Valid z (decodeTable I.time_room C.eval)) input_eq).mp (honest atInput)
end Paper7.WilliamsIKW.HistoryFile
#print axioms Paper7.WilliamsIKW.HistoryFile.for_exp
