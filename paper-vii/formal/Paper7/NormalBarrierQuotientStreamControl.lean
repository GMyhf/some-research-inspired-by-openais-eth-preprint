import Paper7.NormalBarrierQuotientStreamOutput

/-! One completed call appends exactly one byte. A nonterminal record
returns the callee to its entry controls. A terminal record rewinds the
append tape to its original zero and halts. -/
namespace Paper7.NormalBarrier.QuotientRecovery.Collection.Stream
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Relativized Relativized.Counter
open WalshTape.Repeat (fetch)

private theorem forward_ (m : Worker) (ph next : Phase) (r : Fin m.q → Bool) (x : Word) (p : ℤ)
    (xs : Word) (j : ℤ) (go : let v := read (localFile m r x p)
      dispatch m ph v (stream xs j) = some (emit (shift m v 2) next (stream xs j) 1)) :
    Walk m (at_ m ph r x p xs j) (at_ m next m.entry_ x (p+1) xs j) 1 := by
  simpa only [show displacement (1:Fin 3)=0 by rfl,add_zero,show displacement (2:Fin 3)=1 by rfl] using
    moved m ph next r x p xs j 2 1 go

private theorem back_ (m : Worker) (ph next : Phase) (x : Word) (p : ℤ) (xs : Word) (j : ℤ)
    (go : let v := read (localFile m m.entry_ x p)
      dispatch m ph v (stream xs j) = some (emit (shift m v 0) next (stream xs j) 1)) :
    Walk m (at_ m ph m.entry_ x p xs j) (at_ m next m.entry_ x (p-1) xs j) 1 := by
  simpa only [show displacement (1:Fin 3)=0 by rfl,add_zero,show displacement (0:Fin 3)= -1 by rfl,
    sub_eq_add_neg] using moved m ph next m.entry_ x p xs j 0 1 go

theorem collect (m : Worker) (r : Fin m.q → Bool) (a b : Bool) (x xs : Word)
    (halt : m.machine.table[code (read (localFile m r (record_ a b x) 0))] = none) :
    Walk m (at_ m 0 r (record_ a b x) 0 xs xs.length)
      (at_ m 5 m.entry_ (record_ a b x) 5 (xs++[a]) (xs++[a]).length) 5 := by
  let file := record_ a b x
  have A := forward_ m 0 1 r file 0 xs xs.length (by
    change (match m.machine.table[code (read (localFile m r file 0))] with | some a => _ | none => _) = _
    rw [halt])
  have B := forward_ m 1 2 m.entry_ file 1 xs xs.length rfl
  have C := forward_ m 2 3 m.entry_ file 2 xs xs.length rfl
  have D : Walk m (at_ m 3 m.entry_ file 3 xs xs.length)
    (at_ m 4 m.entry_ file 4 (xs++[a]) (xs++[a]).length) 1 := written m m.entry_ a b x xs
  have E := forward_ m 4 5 m.entry_ file 4 (xs++[a]) (xs++[a]).length rfl
  exact then_ A (then_ B (then_ C (then_ D E)))

theorem again (m : Worker) (a : Bool) (x xs : Word) :
    Walk m (at_ m 5 m.entry_ (record_ a false x) 5 xs xs.length)
      (at_ m 0 m.entry_ (record_ a false x) 0 xs xs.length) 5 := by
  let file := record_ a false x
  have A := back_ m 5 6 file 5 xs xs.length (by
    change (if read (localFile m m.entry_ file 5) (.inr (m.src,0)) then _ else _) = _
    rw [read_bit,last_here]; rfl)
  have B := back_ m 6 7 file 4 xs xs.length rfl
  have C := back_ m 7 8 file 3 xs xs.length rfl
  have D := back_ m 8 9 file 2 xs xs.length rfl
  have E := back_ m 9 0 file 1 xs xs.length rfl
  exact then_ A (then_ B (then_ C (then_ D E)))

theorem finish (m : Worker) (a : Bool) (x xs : Word) :
    Walk m (at_ m 5 m.entry_ (record_ a true x) 5 xs xs.length)
      (at_ m 11 m.entry_ (record_ a true x) 5 xs 0) (xs.length+2) := by
  let file := record_ a true x
  let s := fun (ph : Phase) (j : ℤ) => at_ m ph m.entry_ file 5 xs j
  have A : Walk m (s 5 xs.length) (s 10 (xs.length-1)) 1 := by
    have Z := moved m 5 10 m.entry_ file 5 xs xs.length 1 0 (by
      change (if read (localFile m m.entry_ file 5) (.inr (m.src,0)) then _ else _) = _
      rw [read_bit,last_here]; rfl)
    simpa only [show displacement (1:Fin 3)=0 by rfl,show displacement (0:Fin 3)= -1 by rfl,add_zero,
      sub_eq_add_neg] using Z
  have sweep (t : ℕ) (small : t≤xs.length) : Walk m (s 10 (xs.length-1)) (s 10 (xs.length-1-t)) t := by
    induction t with
    | zero => simp only [Nat.cast_zero,sub_zero]; rfl
    | succ t ih =>
      let j : ℤ := xs.length-1-t
      have range_ : 0≤j ∧ j<xs.length := by dsimp only [j]; omega
      have full : stream xs j 1 = true := by
        change outTape xs.reverse j 1 = true
        rw [output_cells]
        obtain ⟨u,eq_⟩ := Int.eq_ofNat_of_zero_le range_.1
        rw [eq_]; exact (at_cell (Fields.word xs) u (by change u<xs.length; omega)).2
      have Z := moved m 10 10 m.entry_ file 5 xs j 1 0 (by
        change (if stream xs j 1 then _ else _) = _
        rw [full]; rfl)
      have step_ : Walk m (s 10 j) (s 10 (j-1)) 1 := by
        simpa only [show displacement (1:Fin 3)=0 by rfl,show displacement (0:Fin 3)= -1 by rfl,add_zero,
          sub_eq_add_neg] using Z
      have through := then_ (ih (by omega)) step_
      simpa only [j,Nat.cast_succ,sub_sub] using through
  have B := sweep xs.length le_rfl
  rw [show (xs.length:ℤ)-1-xs.length= -1 by omega] at B
  have C : Walk m (s 10 (-1)) (s 11 0) 1 := by
    have empty : stream xs (-1) 1 = false := left_blank xs.reverse (-1) (by decide) 1
    exact moved m 10 11 m.entry_ file 5 xs (-1) 1 2 (by
      change (if stream xs (-1) 1 then _ else _) = _
      rw [empty]; rfl)
  have total := then_ A (then_ B C)
  simpa only [show 1+(xs.length+1)=xs.length+2 by omega] using total

end Paper7.NormalBarrier.QuotientRecovery.Collection.Stream

#print axioms Paper7.NormalBarrier.QuotientRecovery.Collection.Stream.collect
#print axioms Paper7.NormalBarrier.QuotientRecovery.Collection.Stream.finish
