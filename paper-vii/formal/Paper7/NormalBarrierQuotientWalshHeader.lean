import Paper7.NormalBarrierQuotientWalshLoader

/-! The only source tape contains the ordinary self-delimited pair of
the unary degree and its sample bits. The loader reads that prefix to
write its own physical stage counter and locate the very first sample. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
open NativeDfsControl.Files Relativized.Counter

def packet (k : ℕ) (xs : List Bool) := tally k ++ false::(tally k++xs)
def begin_ (k : ℕ) := 2*k+1
theorem packet_eq (k : ℕ) (xs : List Bool) : packet k xs = pair (tally k) xs := by
  simp [packet,pair,Tagged.pairWord,Fields.unary,tally]
theorem packet_len (k : ℕ) (xs : List Bool) : (packet k xs).length = begin_ k+xs.length := by
  simp [packet,begin_,tally]; omega
theorem header_bit (k : ℕ) (xs : List Bool) (j : ℕ) (small : j<k) : sourceGlyph (packet k xs) j 0 = true := by
  let x := packet k xs
  have live : j < x.length := by rw [packet_len];dsimp only [begin_]; omega
  have yes := (at_cell (Fields.word x) j live).1
  change sourceGlyph x j 0=true
  change Relativized.RawWriter.sourceCell (Fields.word x) j 0=true
  rw [yes]
  change (tally k++(false::(tally k++xs)))[j]'live=true
  rw [List.getElem_append_left (by simpa only [tally,List.length_replicate] using small)]
  exact List.getElem_replicate ..
theorem delimiter (k : ℕ) (xs : List Bool) : sourceGlyph (packet k xs) k 0 = false := by
  have eq_ := (Scratch.Map.raw_here (tally k) (tally k++xs) false).1
  simpa only [tally,List.length_replicate] using eq_

theorem motion (ph next : Phase) (x : List Bool) (i : ℤ) (fs : List Digit) (j : ℤ) (k : ℕ) (h : ℤ)
    (s b c : Fin 3) (go : route ph (sourceGlyph x i) (digitFile fs j) (Repeat.tickets k h) =
      some {phase:=next,src:=s,bank:=b,count:=c}) :
    step machine (frame ph x i fs j k h) = frame next x (i+displacement s) fs (j+displacement b) k (h+displacement c) :=
  one ph x i fs j k h _ go (by simp) (by simp)

theorem loop_ {q k b : ℕ} (M : Machine q k b) (n : ℕ) (s : ℕ → Config q k b)
    (each : ∀ j<n, step M (s j) = s (j+1)) : run M (s 0) n = s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih (fun j hj => each j (by omega)),each n (by omega)]

theorem header (k : ℕ) (xs : List Bool) :
    let x := packet k xs
    run machine (frame 0 x 0 [] 0 0 0) (2*k+2) = frame 2 x (begin_ k) [] 0 k 0 := by
  let x := packet k xs
  have A := loop_ machine k (fun j => frame 0 x j [] 0 j j) (by
    intro j small
    let e : Edit := {phase:=0,src:=2,bank:=1,count:=2,ticket:=true}
    have run_ := one 0 x j [] 0 j j e (by
      change (if sourceGlyph x j 0 then _ else _) = _; rw [header_bit k xs j small]; rfl) (by decide) (fun _ => rfl)
    simpa only [e,appended,Option.elim_none,moreTickets,if_true,Nat.cast_succ] using run_)
  have B := motion 0 1 x k [] 0 k k 2 1 0 (by
    change (if sourceGlyph x k 0 then _ else _) = _;rw [delimiter]; rfl)
  let s := fun (t : ℕ) => frame 1 x ((k:ℤ)+1+t) [] 0 k ((k:ℤ)-1-t)
  have C := loop_ machine k s (by
    intro t small
    let z : ℤ := (k:ℤ)-1-t
    have hv : Repeat.tickets k z 2 = true := by simp [Repeat.tickets,z]; omega
    have run_ := motion 1 1 x ((k:ℤ)+1+t) [] 0 k z 2 1 0 (by
      change (if Repeat.tickets k z 2 then _ else _) = _; rw [hv]; rfl)
    change step machine (frame 1 x ((k:ℤ)+1+t) [] 0 k z) = frame 1 x ((k:ℤ)+1+(t+1:ℕ)) [] 0 k ((k:ℤ)-1-(t+1:ℕ))
    rw [show (k:ℤ)+1+(t+1:ℕ)=((k:ℤ)+1+t)+1 by omega,show (k:ℤ)-1-(t+1:ℕ)=z+(-1) by dsimp [z];omega]
    exact run_)
  have D := motion 1 2 x (begin_ k) [] 0 k (-1) 1 1 2 rfl
  have push : step machine (frame 0 x k [] 0 k k) = s 0 := by
    simpa only [s,Nat.cast_zero,add_zero,neg_zero,show displacement (0:Fin 3)= -1 by rfl,
      show displacement (1:Fin 3)=0 by rfl,show displacement (2:Fin 3)=1 by rfl,sub_eq_add_neg] using B
  have last : s k = frame 1 x (begin_ k) [] 0 k (-1) := by
    dsimp only [s]; congr 1 <;> dsimp only [begin_] <;> push_cast <;> omega
  change run machine (frame 0 x 0 [] 0 0 0) k = frame 0 x k [] 0 k k at A
  dsimp only
  rw [show 2*k+2=(k+1+k)+1 by omega,run,Sequential.run_add,run]
  change step machine (run machine (step machine (run machine (frame 0 x 0 [] 0 0 0) k)) k)=_
  rw [A,push,C,last,D]
  simp [displacement,x]

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.header
