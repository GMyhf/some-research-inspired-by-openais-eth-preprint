import Paper7.NormalBarrierQuotientWalshFiles
import Paper7.NativeBinaryView

/-! Each real butterfly call reinstalls its complete answer on the two
read tapes, empties its scratch tape, and returns all heads to zero. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming FinitePrecision

theorem tag_length (s : Bool) (bs : List Bool) : (Interleave.tag s bs).length = bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => simp [Interleave.tag,ih]
theorem tag_live (s : Bool) (bs : List Bool) : live (Interleave.tag s bs) := by
  induction bs generalizing s with
  | nil => simp [live,Interleave.tag]
  | cons b bs ih =>
    intro d mem
    rcases List.mem_cons.mp mem with rfl | h
    · rfl
    · exact ih false d h

theorem sizes (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    (Direct.file n xs).length = 2*Direct.cells n xs ∧
    (Interleave.answer n xs).length = 2*Direct.cells n xs := by
  constructor
  · rw [Direct.file,List.length_append,(Direct.half_lengths n xs).1,(Direct.half_lengths n xs).2,two_mul]
  · induction xs with
    | nil => simp [Direct.cells,Interleave.answer]
    | cons xy xs ih =>
      change (_++_++Interleave.answer n xs).length = _
      simp only [List.length_append,tag_length,NativeBinary.encode_length,ih,Direct.cells,
        List.length_cons,Nat.add_mul,one_mul]
      omega
theorem result_live (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) : live (Interleave.answer n xs) := by
  intro d h
  obtain ⟨xy,_,mem⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp mem with left | right
  · exact tag_live _ _ d left
  · exact tag_live _ _ d right

def butterfly : Routine :=
  ⟨_,Direct.staged,Sequential.registers false (Midpoint.ctrl.put .first) Direct.entryControl,
    Sequential.registers true (Midpoint.ctrl.put .done_) (Direct.ctl.put Direct.finish_)⟩
def after (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) : Layout :=
  let N := Direct.cells n xs
  let bs := Direct.file n xs
  let ds := Interleave.answer n xs
  ⟨Interpreter.pick (N:ℤ) (2*N) ds.length,Interpreter.pick bs bs ds⟩
theorem pass (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    Runs butterfly (dup (Direct.file n xs)) (after n xs) (7*Direct.cells n xs+4) := by
  let N := Direct.cells n xs
  let bs := Direct.file n xs
  let ds := Interleave.answer n xs
  obtain ⟨t,cost,all_,halt,_⟩ := Direct.stage n xs
  have begin_ : Direct.begin bs = media (dup bs) butterfly.entry_ := by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,?_⟩
    · funext i; fin_cases i <;> rfl
    · funext i z k
      fin_cases i
      · rfl
      · rfl
      · change output (sym (none : Port) [] z) k = symbol.put (sym (none : Digit) [] z) k
        simp [sym]
        rfl
  have last : Direct.done bs ds N = media (after n xs) butterfly.exit_ := by
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,rfl,?_⟩
    funext i z k
    fin_cases i <;> rfl
  change run Direct.staged (Direct.begin bs) t = Direct.done bs ds N at all_
  change Direct.staged.table[code (read (Direct.done bs ds N))] = none at halt
  rw [begin_,last] at all_
  rw [last] at halt
  exact ⟨t,cost,all_,halt⟩

def reusable := seq (seq (seq (seq butterfly (home 0)) (home 1)) (home 2)) (bank 2)
theorem reuse (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    Runs reusable (dup (Direct.file n xs)) (dup (Interleave.answer n xs)) (16*Direct.cells n xs+16) := by
  let F := after n xs
  let N := Direct.cells n xs
  let bs := Direct.file n xs
  let ds := Interleave.answer n xs
  have size := sizes n xs
  have bsize : bs.length=2*N := size.1
  have dsize : ds.length=2*N := size.2
  have h₀ := rewound 0 F N rfl (show N≤bs.length by omega) (Direct.marked n xs)
  have pos₁ : (atOrigin F 0).heads 1=(2*N:ℕ) := by change (2:ℤ)*N=↑(2*N:ℕ); push_cast; rfl
  have h₁ := rewound 1 (atOrigin F 0) (2*N) pos₁ bsize.ge (Direct.marked n xs)
  have pos₂ : (atOrigin (atOrigin F 0) 1).heads 2=(2*N:ℕ) := congrArg (fun j:ℕ => (j:ℤ)) dsize
  have h₂ := rewound 2 (atOrigin (atOrigin F 0) 1) (2*N) pos₂ dsize.ge (result_live n xs)
  have zero : atOrigin (atOrigin (atOrigin F 0) 1) 2 = ⟨fun _ => 0,F.words⟩ := by
    apply Layout.mk.injEq .. |>.mpr
    refine ⟨?_,rfl⟩
    funext i
    fin_cases i <;> rfl
  have room (i : Fin 3) : (F.words i).length ≤ (F.words 2).length := by
    fin_cases i
    · exact bsize.le.trans dsize.ge
    · exact bsize.le.trans dsize.ge
    · rfl
  have clean := install F.words 2 room (result_live n xs)
  rw [zero] at h₂
  have path := both (both (both (both (pass n xs) h₀) h₁) h₂) clean
  change Runs reusable (dup bs) (dup ds) (7*N+4+1+(N+2)+1+(2*N+2)+1+(2*N+2)+1+(2*ds.length+2)) at path
  rw [dsize,show 7*N+4+1+(N+2)+1+(2*N+2)+1+(2*N+2)+1+(2*(2*N)+2) = 16*N+16 by omega] at path
  exact path

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Files.reuse
