import Paper7.NormalBarrierQuotientWalshStage
import Paper7.NormalBarrierWalshPhysicalMidpoint
import Paper7.WordMultiTapeSequential

/-! One machine finds the midpoint of a marked Walsh file and executes the
whole butterfly directly on its two contiguous halves. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
open FinitePrecision

def firstHalf (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) : List Digit :=
  (words (n+1) xs).map left
def secondHalf (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) : List Digit :=
  (words (n+1) xs).map right
def file (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :=
  firstHalf n xs ++ secondHalf n xs
def cells (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) := xs.length*(n+1)

theorem half_lengths (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    (firstHalf n xs).length = cells n xs ∧ (secondHalf n xs).length = cells n xs := by
  simp [firstHalf,secondHalf,cells,total_length]

private def Fits (f : ℤ → Digit) (p : ℤ) (a : List Digit) :=
  ∀ i : ℕ, f (p+i) = a[i]?.getD none

private theorem front (h : Fits f p (a++b)) (i : Fin a.length) :
    f (p+i.val) = a[i.val] := by
  rw [h,List.getElem?_append_left i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]

private theorem rest (h : Fits f p (a++b)) : Fits f (p+a.length) b := by
  intro i
  simpa only [Nat.cast_add,add_assoc,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left] using h (a.length+i)

private theorem next_edge (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    boundary ((secondHalf n xs)[0]?.getD none) = true := by
  cases xs <;> rfl

private theorem scan_pairs (n : ℕ) (xs : List (Word (n+1) × Word (n+1)))
    (f g : ℤ → Digit) (p q : ℤ) (m : Mode) (old tail : List Digit)
    (L : Fits f p (firstHalf n xs ++ tail)) (R : Fits g q (secondHalf n xs)) :
    ∃ m' : Mode, Runs prog f g ⟨forward true m,p,q,old⟩ (3*cells n xs)
      ⟨forward true m',p+cells n xs,q+cells n xs,old++Interleave.answer n xs⟩ := by
  induction xs generalizing p q m old with
  | nil => exact ⟨m,by simp [cells,Runs,run,Interleave.answer]⟩
  | cons xy xs ih =>
    rcases xy with ⟨x,y⟩
    let a := (word (n+1) x.val y.val true).map left
    let b := (word (n+1) x.val y.val true).map right
    have la : a.length = n+1 := by simp [a,word_length]
    have lb : b.length = n+1 := by simp [b,word_length]
    have l : Fits f p (a++(firstHalf n xs++tail)) := by
      simpa [firstHalf,words,a,List.append_assoc] using L
    have r : Fits g q (b++secondHalf n xs) := by simpa [secondHalf,words,b] using R
    have lnext := rest l
    have rnext := rest r
    rw [la] at lnext
    rw [lb] at rnext
    have edge : boundary (g (q+(n+1:ℕ))) = true := by
      have h := rnext 0
      rw [Nat.cast_zero,add_zero] at h
      exact (congrArg boundary h).trans (next_edge n xs)
    obtain ⟨u,step_⟩ := pair_pass n x y f g p q m old
      (fun i => by simpa [a] using front l ⟨i.val,la.symm ▸ i.isLt⟩)
      (fun i => by simpa [b] using front r ⟨i.val,lb.symm ▸ i.isLt⟩) edge
    obtain ⟨v,more⟩ := ih (p+(n+1:ℕ)) (q+(n+1:ℕ)) u _ lnext rnext
    have all_ := step_.chain prog more
    have size : cells n ((x,y)::xs) = (n+1)+cells n xs := by
      simp only [cells,List.length_cons,Nat.add_mul,one_mul,Nat.add_comm]
    refine ⟨v,?_⟩
    simpa only [size,Nat.mul_add,Nat.cast_add,add_assoc,Interleave.answer,List.flatMap_cons,
      List.append_assoc] using all_

theorem from_halves (n : ℕ) (xs : List (Word (n+1) × Word (n+1))) :
    let f := sym (none : Digit) (file n xs)
    let N := cells n xs
    let last_ := config prog f f ⟨finish_,N,2*N,Interleave.answer n xs⟩
    run machine_ (config prog f f ⟨forward true entry,0,N,[]⟩) (3*N+1) = last_ ∧
      machine_.table[code (read last_)] = none := by
  let a := firstHalf n xs
  let b := secondHalf n xs
  let f := sym (none : Digit) (file n xs)
  let N := cells n xs
  have here : Fits f 0 (a++b) := by intro i; simp [f,file,a,b,sym]
  have second := rest here
  simp only [zero_add] at second
  change Fits f ((firstHalf n xs).length:ℤ) (secondHalf n xs) at second
  rw [(half_lengths n xs).1] at second
  obtain ⟨m,all_⟩ := scan_pairs n xs f f 0 N entry [] b here second
  simp only [zero_add,List.nil_append] at all_
  have blank : f (N+N) = none := by
    have h := second N
    simpa [N,List.getElem?_eq_none ((half_lengths n xs).2.le)] using h
  have last : Runs prog f f ⟨forward true m,N,N+N,Interleave.answer n xs⟩ 1
      ⟨finish_,N,N+N,Interleave.answer n xs⟩ := by
    have h := single prog f f (⟨forward true m,N,N+N,Interleave.answer n xs⟩ : Streaming.State State Digit)
    cases hf : f N <;> simpa [next,prog,transition,forward,blank,hf,stop,displacement] using h
  have whole := all_.chain prog last
  have holds (m : State) (l r : Digit) (h : stopped m = true) :
      prog.transition m l r = ⟨m,1,1,none⟩ := by
    rcases m with ⟨s,u⟩
    cases s <;> simp_all [stopped,prog,transition]
  refine ⟨?_,?_⟩
  · rw [machine_,halt_run prog stopped holds]
    simpa only [two_mul] using whole
  · rw [machine_,halt_table]; rfl

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct.from_halves
