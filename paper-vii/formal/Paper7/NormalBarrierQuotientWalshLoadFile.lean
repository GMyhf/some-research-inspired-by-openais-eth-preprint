import Paper7.NormalBarrierQuotientWalshLoadWord

/-! The loader scans every sample of a single ordinary input and rewinds
both completed marked tables before handing them to the Walsh program. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming CircuitLanguages CircuitLanguages.Preparation
open NativeDfsControl.Files Relativized.Counter

def prefix_ (k : ℕ) := tally k++[false]++tally k
theorem prefix_len (k : ℕ) : (prefix_ k).length=begin_ k := by simp [prefix_,begin_,tally];omega
theorem given (k : ℕ) (xs : List Bool) : packet k xs=prefix_ k++xs := by simp [packet,prefix_,List.append_assoc]

theorem numbered (l xs : List Bool) (p : Fin xs.length) :
    sourceGlyph (l++xs) ((l.length:ℤ)+p.val) 0=xs.get p ∧ sourceGlyph (l++xs) ((l.length:ℤ)+p.val) 1=true := by
  have ofNat : (l.length:ℤ)+p.val=(l.length+p.val:ℕ) := by push_cast;rfl
  rw [ofNat]
  have ok : l.length+p.val < (l++xs).length := by simp [p.isLt]
  have val := at_cell (Fields.word (l++xs)) (l.length+p.val) ok
  refine ⟨val.1.trans ?_,val.2⟩
  change (l++xs)[l.length+p.val]'ok = _
  rw [List.getElem_append_right (by omega)]
  simp

theorem rows (k : ℕ) (x : List Bool) (src : List Bool) (i : ℤ) (fs : List Digit)
    (points : ∀ p : Fin src.length, sourceGlyph x (i+p.val) 0=src.get p ∧ sourceGlyph x (i+p.val) 1=true) :
    let dst := fs++encoded k src
    run machine (frame 2 x i fs fs.length k 0) (src.length*(2*k+3)) =
      frame 2 x (i+src.length) dst dst.length k 0 := by
  induction src generalizing i fs with
  | nil => simp [encoded,run]
  | cons a as ih =>
    have start := points ⟨0,by simp⟩
    simp only [Nat.cast_zero,add_zero] at start
    have bit_ := write_word k x i a fs start.2 start.1
    let ys := fs++word_ k a
    have tailPoints (j : Fin as.length) : sourceGlyph x (i+1+j.val) 0=as.get j ∧ sourceGlyph x (i+1+j.val) 1=true := by
      have next := points ⟨j.val+1,by simp [j.isLt]⟩
      have pos : i+(j.val+1:ℕ)=i+1+j.val := by omega
      rw [pos] at next
      exact next
    have after_ := ih (i+1) ys tailPoints
    dsimp only
    rw [List.length_cons,Nat.succ_mul, Nat.add_comm (as.length*(2*k+3)),Sequential.run_add,bit_]
    change run machine (frame 2 x (i+1) ys ys.length k 0) (as.length*(2*k+3)) = _
    rw [after_]
    have pos : i+1+as.length=i+(as.length+1:ℕ) := by omega
    simp only [ys,pos,encoded,List.flatMap_cons,List.append_assoc]

theorem occupied (k : ℕ) (xs : List Bool) : Files.live (encoded k xs) := by
  intro d hd
  obtain ⟨a,_,mem⟩ := List.mem_flatMap.mp hd
  rcases List.mem_cons.mp mem with rfl | rest
  · rfl
  · exact (List.eq_of_mem_replicate rest) ▸ rfl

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

def cost (k len : ℕ) := 2*k+2+len*(2*k+3)+(len*(k+1)+2)
theorem full (k : ℕ) (xs : List Bool) :
    let x := packet k xs
    let last := frame 6 x x.length (encoded k xs) 0 k 0
    run machine (frame 0 x 0 [] 0 0 0) (cost k xs.length)=last ∧ Repeat.fetch machine last=none := by
  let x := packet k xs
  have data (j : Fin xs.length) : sourceGlyph x ((begin_ k:ℕ)+ (j.val:ℤ)) 0=xs.get j ∧
      sourceGlyph x ((begin_ k:ℕ)+(j.val:ℤ)) 1=true := by
    rw [show x=prefix_ k++xs from given ..,←prefix_len k];exact numbered _ _ j
  have pass := rows k x xs (begin_ k) [] data
  simp only [List.nil_append] at pass
  rw [show (begin_ k:ℤ)+xs.length=x.length by dsimp only [x];rw [packet_len];push_cast;rfl] at pass
  have stop : sourceGlyph x x.length 1=false := after_cell (Fields.word x)
  have back := rewind k x x.length (encoded k xs) (occupied k xs) stop
  dsimp only;refine ⟨?_,?_⟩
  · rw [cost,Sequential.run_add machine _ (2*k+2+xs.length*(2*k+3)) (xs.length*(k+1)+2),
      Sequential.run_add machine _ (2*k+2) (xs.length*(2*k+3)),header]
    change run machine (run machine (frame 2 x (begin_ k) [] 0 k 0) (xs.length*(2*k+3))) (xs.length*(k+1)+2)=_
    change run machine (frame 2 x (begin_ k) [] 0 k 0) (xs.length*(2*k+3)) = _ at pass
    rw [pass,←file_len,back]
  · rw [instruction];rfl

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Loader.full
