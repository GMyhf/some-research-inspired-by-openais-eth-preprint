import Paper7.NormalBarrierQuotientWalshAddresses

/-! Both reference and coefficient words are read from the arithmetic banks.
A scan emits one ordered Boolean per word, in a fixed number of transitions. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

def bitmap (same : Bool) (k : ℕ) (zs : List ℤ) (r : ℤ) := zs.map (fun z => winner same (row k z r))
def tape_ (k : ℕ) (zs : List ℤ) := sym none (IntegerFile.pack (k+1) zs)

theorem at_end (k : ℕ) (zs : List ℤ) : tape_ k zs (zs.length*(k+1):ℕ)=none := by
  change sym none (IntegerFile.pack (k+1) zs) (zs.length*(k+1):ℕ)=none
  rw [←pack_len]
  simp only [sym,if_neg (Int.not_lt.mpr (Int.natCast_nonneg _)),Int.toNat_natCast,List.getElem?_eq_none (le_refl _),Option.getD_none]

theorem row_get (k : ℕ) (z r : ℤ) (i : Fin (row k z r).bits.length) :
    (row k z r).bits.get i = (bit (k+1) z (i.cast (row_len ..)),bit (k+1) r (i.cast (row_len ..))) := by
  simp only [List.get_eq_getElem,row_bits,List.getElem_ofFn]
  rfl

theorem one_row (same : Bool) (k : ℕ) (r : ℤ) (xs : List ℤ) (i : Fin (r::xs).length) (out : List (Option Bool)) :
    let zs := r::xs
    let start := i.val*(k+1)
    let finish := (i.val+1)*(k+1)
    let b := row k (zs.get i) r
    Runs (pass same) (tape_ k zs) (tape_ k zs) ⟨fresh,start,0,out⟩ (price (k+1))
      ⟨fresh,finish,0,out++[some (winner same b)]⟩ := by
  let zs := r::xs
  let F := tape_ k zs
  let b := row k (zs.get i) r
  let w := k+1
  let p := i.val*w
  have len : b.bits.length=w := row_len ..
  have L (u : Fin b.bits.length) : F ((p:ℤ)+u.val)=some (decide (u.val=0),(b.bits.get u).1) := by
    rw [row_get,←Nat.cast_add];exact packed_at w zs i (u.cast len)
  have R (u : Fin b.bits.length) : F u.val=some (decide (u.val=0),(b.bits.get u).2) := by
    rw [row_get]
    simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add,List.get_cons_zero] using packed_at w (r::xs) ⟨0,by simp⟩ (u.cast len)
  have finish : (p:ℤ)+b.bits.length=((i.val+1)*w:ℕ) := by rw [len,Nat.succ_mul,←Nat.cast_add]
  have B : boundary (F ((p:ℤ)+b.bits.length))=true := by
    rw [finish]
    by_cases h : i.val+1<zs.length
    · have first_ := packed_at w zs ⟨i.val+1,h⟩ (0:Fin (k+1))
      change boundary (sym none (IntegerFile.pack w zs) ((i.val+1)*w:ℕ))=true
      rw [show sym none _ ((i.val+1)*w:ℕ)=_ from (by simpa only [Fin.val_zero,Nat.add_zero] using first_)]
      rfl
    · have hi : i.val<zs.length := i.isLt
      rw [show i.val+1=zs.length by omega,show F ((zs.length*w:ℕ):ℤ)=none from at_end k zs]
      rfl
  have call_ := word same b F F p out L R B rfl
  rw [finish,len] at call_
  exact call_

theorem scan (same : Bool) (k : ℕ) (r : ℤ) (xs : List ℤ) (j : ℕ) (hj : j≤(r::xs).length) :
    let F := tape_ k (r::xs)
    let flags := bitmap same k (r::xs) r
    Runs (pass same) F F ⟨fresh,0,0,[]⟩ (j*price (k+1))
      ⟨fresh,(j*(k+1):ℕ),0,(flags.take j).map some⟩ := by
  let F := tape_ k (r::xs)
  let flags := bitmap same k (r::xs) r
  induction j with
  | zero => simp only [Nat.zero_mul,Nat.cast_zero,List.take_zero,List.map_nil];rfl
  | succ j ih =>
    have idx : j<(r::xs).length := hj
    have bound : j<flags.length := by simpa only [flags,bitmap,List.length_map] using idx
    have through := (ih (by omega)).chain (pass same) (one_row same k r xs ⟨j,idx⟩ ((flags.take j).map some))
    change Runs _ F F _ _ ⟨_,_,_,(flags.take (j+1)).map some⟩
    rw [List.take_succ_eq_append_getElem bound,List.map_append,Nat.succ_mul j (price (k+1))]
    have elem : flags[j]=winner same (row k ((r::xs).get ⟨j,idx⟩) r) := List.getElem_map ..
    rw [elem];exact through

def finalCost (k n : ℕ) := n*price (k+1)+1

theorem file (same : Bool) (k : ℕ) (r : ℤ) (xs : List ℤ) :
    let zs := r::xs
    let F := tape_ k zs
    let start := config (pass same) F F ⟨fresh,0,0,[]⟩
    let finish := config (pass same) F F ⟨stop,(zs.length*(k+1):ℕ),0,(bitmap same k zs r).map some⟩
    run (machine same) start (finalCost k zs.length)=finish ∧
      Repeat.fetch (machine same) finish=none := by
  let zs := r::xs
  let F := tape_ k zs
  let J := zs.length*(k+1)
  let out := (bitmap same k zs r).map some
  have all_ := scan same k r xs zs.length (le_refl _)
  dsimp only at all_
  have n : zs.length = (bitmap same k zs r).length := (List.length_map ..).symm
  rw [show (bitmap same k (r::xs) r).take zs.length=bitmap same k zs r from List.take_of_length_le n.ge] at all_
  have last_ : Runs (pass same) F F ⟨fresh,J,0,out⟩ 1 ⟨stop,J,0,out⟩ := by
    simpa only [next,pass,route,fresh,show F (J:ℤ)=none from at_end k zs,Bool.false_eq_true,if_false,Bool.false_and,
      show displacement (1:Fin 3)=0 by rfl,add_zero,Option.toList_none,List.append_nil] using
        single (pass same) F F ⟨fresh,J,0,out⟩
  have h := all_.chain (pass same) last_
  have holds (s : State_) (a b : Digit) (hs : s.stopped=true) : (pass same).transition s a b=⟨s,1,1,none⟩ := by
    simp only [pass,route,hs,if_true]
  constructor
  · rw [machine,halt_run (pass same) State_.stopped holds];exact h
  · exact halt_table (pass same) State_.stopped F F ⟨stop,J,0,out⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.CheckWords.file
