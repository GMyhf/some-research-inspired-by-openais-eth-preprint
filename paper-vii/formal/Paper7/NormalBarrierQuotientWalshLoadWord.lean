import Paper7.NormalBarrierQuotientWalshHeader

/-! One actual input bit is written at the low end of a marked integer
word. The counter tape supplies exactly k zero digits and returns to zero. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FinitePrecision

def zeroDigit : Digit := some (false,false)
def word_ (k : ℕ) (b : Bool) : List Digit := some (true,b) :: List.replicate k zeroDigit
def encoded (k : ℕ) (xs : List Bool) := xs.flatMap (word_ k)

theorem word_len (k : ℕ) (b : Bool) : (word_ k b).length=k+1 := by simp [word_]
theorem file_len (k : ℕ) (xs : List Bool) : (encoded k xs).length=xs.length*(k+1) := by
  induction xs with
  | nil => simp [encoded]
  | cons b bs ih =>
    simp only [encoded,List.flatMap_cons,List.length_append,word_len,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem padding (k : ℕ) (x : List Bool) (i : ℤ) (fs : List Digit) :
    let dst := fs++List.replicate k zeroDigit
    run machine (frame 3 x i fs fs.length k 0) (2*k+2) = frame 2 x i dst dst.length k 0 := by
  let ys := fun t => fs++List.replicate t zeroDigit
  let F := fun t : ℕ => frame 3 x i (ys t) (ys t).length k t
  have straight := loop_ machine k F (by
    intro j small
    have tick : Repeat.tickets k j 2 = true := by simp [Repeat.tickets,small]
    let e : Edit := {phase:=3,src:=1,bank:=2,count:=2,digit:=some (false,false)}
    have step_ := one 3 x i (ys j) (ys j).length k j e (by
      change (if Repeat.tickets k j 2 then _ else _) = _; rw [tick]; rfl) (fun _ => rfl) (by simp [e])
    have more : ys (j+1) = ys j++[zeroDigit] := by simp [ys,List.replicate_succ',List.append_assoc]
    have length_ : ((ys (j+1)).length:ℤ) = (ys j).length+1 := by simp [more]
    change step machine (F j) = frame 3 x i (ys (j+1)) (ys (j+1)).length k (j+1:ℕ)
    rw [length_,more,Nat.cast_succ]
    simpa only [F,e,appended,Option.elim_some,moreTickets,Bool.false_eq_true,if_false,
      show displacement (1:Fin 3)=0 by rfl,add_zero] using step_)
  have wall : Repeat.tickets k k 2 = false := by simp [Repeat.tickets]
  have turn := motion 3 4 x i (ys k) (ys k).length k k 1 1 0 (by
    change (if Repeat.tickets k k 2 then _ else _) = _; rw [wall]; rfl)
  let G := fun t : ℕ => frame 4 x i (ys k) (ys k).length k ((k:ℤ)-1-t)
  have back := loop_ machine k G (by
    intro t small
    let z : ℤ := (k:ℤ)-1-t
    have mark_ : Repeat.tickets k z 2 = true := by simp [Repeat.tickets,z]; omega
    have step_ := motion 4 4 x i (ys k) (ys k).length k z 1 1 0 (by
      change (if Repeat.tickets k z 2 then _ else _) = _;rw [mark_];rfl)
    change step machine (G t) = frame 4 x i (ys k) (ys k).length k ((k:ℤ)-1-(t+1:ℕ))
    rw [show (k:ℤ)-1-(t+1:ℕ)=z+(-1) by dsimp only [z]; omega]
    simpa only [G,show displacement (1:Fin 3)=0 by rfl,add_zero] using step_)
  have finish := motion 4 2 x i (ys k) (ys k).length k (-1) 1 1 2 rfl
  have start : F 0 = frame 3 x i fs fs.length k 0 := by simp [F,ys]
  have middle : step machine (F k) = G 0 := by
    simpa only [F,G,Nat.cast_zero,neg_zero,show displacement (1:Fin 3)=0 by rfl,
      show displacement (0:Fin 3)= -1 by rfl,add_zero,sub_eq_add_neg] using turn
  have stop_ : G k = frame 4 x i (ys k) (ys k).length k (-1) := by
    rw [show G k=frame 4 x i (ys k) (ys k).length k ((k:ℤ)-1-k) from rfl,show (k:ℤ)-1-k= -1 by omega]
  rw [start] at straight
  dsimp only
  rw [show 2*k+2=(k+1+k)+1 by omega,run,Sequential.run_add,run,straight,middle,back,stop_,finish]
  simp [displacement,ys]

theorem write_word (k : ℕ) (x : List Bool) (i : ℤ) (b : Bool) (fs : List Digit)
    (on_ : sourceGlyph x i 1=true) (data_ : sourceGlyph x i 0=b) :
    let dst := fs++word_ k b
    run machine (frame 2 x i fs fs.length k 0) (2*k+3) = frame 2 x (i+1) dst dst.length k 0 := by
  let e : Edit := {phase:=3,src:=2,bank:=2,count:=1,digit:=some (true,b)}
  have start := one 2 x i fs fs.length k 0 e (by
    change (if sourceGlyph x i 1 then _ else _) = _;rw [on_,data_];rfl) (fun _ => rfl) (by simp [e])
  let ys := fs++[some (true,b)]
  have ready : step machine (frame 2 x i fs fs.length k 0) = frame 3 x (i+1) ys ys.length k 0 := by
    simpa only [ys,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one] using start
  have body := padding k x (i+1) ys
  rw [show 2*k+3=1+(2*k+2) by omega,Sequential.run_add]
  change run machine (step machine (frame 2 x i fs fs.length k 0)) _ = _
  rw [ready,body]; simp [ys,word_,List.append_assoc]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.write_word
