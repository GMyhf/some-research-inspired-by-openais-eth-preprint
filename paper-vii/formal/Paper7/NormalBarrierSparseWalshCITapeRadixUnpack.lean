import Paper7.NormalBarrierQuotientWalshLoadFile
import Paper7.NormalBarrierSparseWalshCITapeRadixMachine

/-! An ordinary binary packet supplies the radix width and a pair of bits
for each tagged input cell. Alternating phases read the two bits,
write the complete marked alphabet symbol and advance both data banks. -/
namespace Paper7.NormalBarrier.SparseWalshCI.RadixInput
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming
open QuotientRecovery.WalshTape CircuitLanguages CircuitLanguages.Preparation FiniteControl Relativized ReductionLanguages
open Loader (Phase Glyph ctrl Edit action sourceGlyph digitFile frame look appended moreTickets extendDigits extendCounter loop_ header_bit delimiter packet begin_)

def route (ph : Phase) (src bank counter : Glyph) : Option Edit :=
  match ph.val with
  | 2 => if src 1 then some {phase:=if src 0 then 4 else 3,src:=2,bank:=1,count:=1}
    else some {phase:=5,src:=1,bank:=0,count:=1}
  | 3 => some {phase:=2,src:=2,bank:=2,count:=1,digit:=some (false,src 0)}
  | 4 => some {phase:=2,src:=2,bank:=2,count:=1,digit:=some (true,src 0)}
  | _ => Loader.route ph src bank counter

def program (v : Query 7 5 4 → Bool) :=
  let ports := fun i b => v (.inr (i,b))
  (route (phase (q:=0) (v ∘ Sum.inl)) (ports 0) (ports 1) (ports 4)).map (fun e => action e ports)
def machine : Machine 7 5 4 := ⟨Vector.ofFn (fun i => program (decodeKey i))⟩


theorem instruction (ph : Phase) (x : List Bool) (i : ℤ) (fs : List Digit) (j : ℤ) (n : ℕ) (h : ℤ) :
    let C := frame ph x i fs j n h
    Repeat.fetch machine C = (route ph (sourceGlyph x i) (digitFile fs j) (Repeat.tickets n h)).map (fun e => action e (look C)) := by
  dsimp only
  rw [machine,Repeat.lookup_table,program]
  change (route (phase (q:=0) (ctrl ph)) _ _ _).map _ = _
  rw [show phase (q:=0) (ctrl ph)=ph from phase_exact ph (fun i : Fin 0 => i.elim0)]; rfl


theorem one (ph : Phase) (x : List Bool) (i : ℤ) (fs : List Digit) (j : ℤ) (n : ℕ) (h : ℤ) (e : Edit)
    (go : route ph (sourceGlyph x i) (digitFile fs j) (Repeat.tickets n h) = some e)
    (dst : e.digit.isSome=true → j=fs.length) (cnt : e.ticket=true → h=n) :
    step machine (frame ph x i fs j n h) = frame e.phase x (i+displacement e.src)
      (appended fs e.digit) (j+displacement e.bank) (moreTickets n e.ticket) (h+displacement e.count) := by
  let C := frame ph x i fs j n h
  have inst : Repeat.fetch machine C = some (action e (look C)) := by rw [instruction,go]; rfl
  rw [Repeat.step_from inst]
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext s; fin_cases s <;> rfl
  · funext s z b; fin_cases s
    · change (if z=i then sourceGlyph x i b else sourceGlyph x z b) = sourceGlyph x z b
      by_cases eq_ : z=i <;> simp [eq_]
    · exact extendDigits fs j e.digit dst z b
    · exact extendDigits fs j e.digit dst z b
    · change (if z=0 then false else false)=false
      simp only [ite_self]
    · exact extendCounter n h e.ticket cnt z b


theorem motion (ph next : Phase) (x : List Bool) (i : ℤ) (fs : List Digit) (j : ℤ) (k : ℕ) (h : ℤ)
    (s b c : Fin 3) (go : route ph (sourceGlyph x i) (digitFile fs j) (Repeat.tickets k h) =
      some {phase:=next,src:=s,bank:=b,count:=c}) :
    step machine (frame ph x i fs j k h) = frame next x (i+displacement s) fs (j+displacement b) k (h+displacement c) :=
  one ph x i fs j k h _ go (by simp) (by simp)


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


theorem rewind (k : ℕ) (x : List Bool) (i : ℤ) (fs : List Digit) (live : Files.live fs)
    (end_ : sourceGlyph x i 1=false) :
    run machine (frame 2 x i fs fs.length k 0) (fs.length+2) = frame 6 x i fs 0 k 0 := by
  have turn := motion 2 5 x i fs fs.length k 0 1 0 1 (by
    change (if sourceGlyph x i 1 then _ else _) = _;rw [end_];rfl)
  let G := fun t : ℕ => frame 5 x i fs ((fs.length:ℤ)-1-t) k 0
  have sweep := loop_ machine fs.length G (by
    intro t small
    let z : ℤ := (fs.length:ℤ)-1-t
    let j : ℕ := fs.length-1-t
    have pos : z=(j:ℤ) := by dsimp only [z,j];omega
    have good : j<fs.length := by dsimp only [j];omega
    have valid : digitFile fs z 2=true := by
      rw [pos];change (symbol.put (sym none fs j)) 2=true
      rw [Files.noBlank]
      simpa only [sym,if_neg (Int.not_lt.mpr (Int.natCast_nonneg j)),Int.toNat_natCast,
        List.getElem?_eq_getElem good,Option.getD_some] using live _ (List.getElem_mem good)
    have step_ := motion 5 5 x i fs z k 0 1 0 1 (by
      change (if digitFile fs z 2 then _ else _) = _;rw [valid];rfl)
    change step machine (G t) = frame 5 x i fs ((fs.length:ℤ)-1-(t+1:ℕ)) k 0
    rw [show (fs.length:ℤ)-1-(t+1:ℕ)=z+(-1) by dsimp only [z];omega]
    simpa only [G,show displacement (1:Fin 3)=0 by rfl,add_zero] using step_)
  have ready : step machine (frame 2 x i fs fs.length k 0)=G 0 := by
    simpa only [G,Nat.cast_zero,sub_eq_add_neg,neg_zero,add_zero,show displacement (1:Fin 3)=0 by rfl,
      show displacement (0:Fin 3)= -1 by rfl] using turn
  have left : G fs.length=frame 5 x i fs (-1) k 0 := by
    dsimp only [G];rw [show (fs.length:ℤ)-1-fs.length= -1 by omega]
  have stop := motion 5 6 x i fs (-1) k 0 1 2 1 rfl
  rw [show fs.length+2=1+fs.length+1 by omega,run,Sequential.run_add]
  change step machine (run machine (step machine (frame 2 x i fs fs.length k 0)) fs.length)=_
  rw [ready,sweep,left,stop];simp [displacement]


end Paper7.NormalBarrier.SparseWalshCI.RadixInput
#print axioms Paper7.NormalBarrier.SparseWalshCI.RadixInput.header
#print axioms Paper7.NormalBarrier.SparseWalshCI.RadixInput.rewind

