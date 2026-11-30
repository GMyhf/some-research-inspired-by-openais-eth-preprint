import CanonicalRowsCP
import DoubleTrackTrim
import Paper7.CircuitLanguagePhysicalPreimage
import Paper7.CircuitBlocksDeployedReversal

namespace SharpETH.PortTrim.CP74
open Paper7.WordSimulation.MultiTape
open Paper7.ReductionLanguages
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation
open SharpUpper.Canonical.Physical.CPCursor
open SharpUpper.Canonical.Physical
set_option maxHeartbeats 1800000

def trimDriver : Cursors.Driver Mode (Option Bool) (Option Bool) 2 1 2 :=
  { rowDriver with transition := (fun q x =>
      match q, x 0 with
      | .tag, some false => ⟨.tag, fun _ => 2, none⟩
      | .tag, some true => ⟨.payload, fun _ => 2, some (some true)⟩
      | .tag, none => ⟨.done, fun _ => 1, some (some false)⟩
      | .payload, some b => ⟨.payload, fun _ => 2, some (some b)⟩
      | _, _ => ⟨.done, fun _ => 1, none⟩) }

def trimTM := Cursors.haltMachine trimDriver rowStop
def trimConfig (bits : (List Bool)) (pos : Nat) (q : Mode) (out : (List Bool)) :
    Config 2 2 2 :=
  Cursors.frame trimDriver (tape bits) ⟨q, fun _ => pos, out.map some⟩

def nextMode (q : Mode) (b : Bool) := (trimDriver.transition q fun _ => some b).mode
def emit (q : Mode) (b : Bool) : (List Bool) :=
  if q = .payload ∨ (q = .tag ∧ b = true) then [b] else []
def emitFinal (q : Mode) : (List Bool) := if q = .tag then [false] else []

theorem step_cell (pre tail out : (List Bool)) (b : Bool) (q : Mode)
    (hq : q = .tag ∨ q = .payload) :
    Paper7.WordSimulation.MultiTape.step trimTM (trimConfig (pre ++ b::tail) pre.length q out) =
      trimConfig (pre ++ b::tail) (pre.length+1) (nextMode q b) (out ++ emit q b) := by
  have seen : (fun i : Fin 1 => tape (pre ++ b::tail) i pre.length) = fun _ => some b := by
    funext i
    simp [tape]
  have live : rowStop q (fun i : Fin 1 => tape (pre ++ b::tail) i pre.length) = false := by
    rcases hq with rfl | rfl <;> rfl
  unfold trimTM trimConfig
  rw [Cursors.active_one trimDriver rowStop _ _ live, seen]
  rcases hq with rfl | rfl <;> cases b <;>
    simp [trimDriver,Cursors.advance,nextMode,emit,displacement]

def result (q : Mode) : (List Bool) → (List Bool)
  | [] => emitFinal q
  | b :: tail => emit q b ++ result (nextMode q b) tail

theorem result_bound (q : Mode) (w : (List Bool)) :
    (result q w).length ≤ w.length+1 := by
  induction w generalizing q with
  | nil => by_cases h : q=.tag <;> simp [result,emitFinal,h]
  | cons b w ih =>
    have h := ih (nextMode q b)
    have he : (emit q b).length ≤ 1 := by unfold emit; split <;> simp
    simp only [result,List.length_append,List.length_cons]
    omega
theorem step_end (pre out : (List Bool)) (q : Mode) (hq : q=.tag ∨ q=.payload) :
    Paper7.WordSimulation.MultiTape.step trimTM (trimConfig pre pre.length q out) =
      trimConfig pre pre.length .done (out ++ emitFinal q) := by
  have seen : (fun i : Fin 1 => tape pre i pre.length) = fun _ => none := by
    funext i
    simp [tape]
  have live : rowStop q (fun i : Fin 1 => tape pre i pre.length) = false := by
    rcases hq with rfl | rfl <;> rfl
  unfold trimTM trimConfig
  rw [Cursors.active_one trimDriver rowStop _ _ live,seen]
  rcases hq with rfl | rfl <;> simp [trimDriver,Cursors.advance,displacement,emitFinal]

theorem run_trim (tail pre out : (List Bool)) (q : Mode) (hq : q=.tag ∨ q=.payload) :
    Paper7.WordSimulation.MultiTape.run trimTM (trimConfig (pre++tail) pre.length q out)
      (tail.length+1) = trimConfig (pre++tail) (pre.length+tail.length) .done (out ++ result q tail) := by
  induction tail generalizing pre out q with
  | nil => simpa [result] using step_end pre out q hq
  | cons b tail ih =>
    have hp : nextMode q b=.tag ∨ nextMode q b=.payload := by
      rcases hq with rfl | rfl <;> cases b <;> decide
    have more := ih (pre++[b]) (out++emit q b) (nextMode q b) hp
    have e : (pre ++ [b]) ++ tail = pre ++ b::tail := by simp
    have lp : (pre++[b]).length = pre.length+1 := by simp
    rw [show (b::tail).length+1 = 1+(tail.length+1) by simp; omega,
      Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add,
      show Paper7.WordSimulation.MultiTape.run trimTM (trimConfig (pre++b::tail) pre.length q out) 1 =
        Paper7.WordSimulation.MultiTape.step trimTM (trimConfig (pre++b::tail) pre.length q out) from rfl,
      step_cell pre tail out b q hq, ← lp, ← e,more]
    simp only [List.length_cons,lp,result,List.append_assoc]
    congr 1
    omega

open Paper7.CircuitLanguages Paper7.CircuitLanguages.Relativized

theorem word_glyph_eq (word : List Bool) (j : Int) (b : Fin 2) :
    nativeGlyph (tape word 0 j) b = RawWriter.sourceCell (Fields.word word) j b := by
  by_cases neg : j < 0
  · simp [nativeGlyph,tape,RawWriter.sourceCell,neg]
  · by_cases inside : j.toNat < word.length
    · fin_cases b <;> simp [nativeGlyph,tape,RawWriter.sourceCell,Fields.word,neg,inside]
    · fin_cases b <;> simp [nativeGlyph,tape,RawWriter.sourceCell,Fields.word,neg,inside]

def trimDecider : Decider := ⟨2,2,trimTM,trimDriver.register.put .tag,0⟩

theorem trim_done (word : List Bool) (pos : Nat) (out : (List Bool)) :
    trimDecider.stopped (trimConfig word pos .done out) :=
  Cursors.inactive trimDriver rowStop _ _ rfl

theorem trim_initial (x : Input) : trimDecider.initial x =
    trimConfig (Fields.bits x) 0 .tag [] := by
  apply (Config.mk.injEq ..).mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    fin_cases i <;> rfl
  · funext i j b
    change (trimDecider.initial x).tape i j b = _
    rw [source_cells]
    fin_cases i
    · change RawWriter.sourceCell x j b = nativeGlyph (tape (Fields.bits x) 0 j) b
      rw [word_glyph_eq,Fields.word_bits]
    · change false = nativeGlyph (Streaming.sym none [] j) b
      simp [Streaming.sym,nativeGlyph]

theorem trim_output (word : List Bool) (pos : Nat) (q : Mode) (out : (List Bool)) (j : Int) (b : Fin 2) :
    (trimConfig word pos q out).tape 1 j b = RawWriter.sourceCell (Fields.word out) j b := by
  have h : Streaming.sym none (out.map some) j = tape out 0 j := by
    by_cases neg : j < 0
    · simp [Streaming.sym,tape,neg]
    · cases hh : out[j.toNat]? <;> simp [Streaming.sym,tape,neg,List.getElem?_map,hh]
  change nativeGlyph (Streaming.sym none (out.map some) j) b = _
  rw [h,word_glyph_eq]

def trimRewind := RewindWindow.machine (1 : Fin 2) blankBit
def trimWarm := pipe trimDecider trimRewind (RewindWindow.glyph .skip) 0

def trimOut : Fin trimWarm.k := ⟨1, by decide⟩

theorem trim_warmed {x : Input} {t pos : Nat} {out : (List Bool)}
    (h : Paper7.WordSimulation.MultiTape.run trimTM (trimDecider.initial x) t =
      trimConfig (Fields.bits x) pos .done out) :
    ∃ u ≤ t+out.length+3, let C := (Paper7.WordSimulation.MultiTape.run trimWarm.machine (trimWarm.initial x) u)
      trimWarm.stopped C ∧ C.head trimOut=0 ∧
        ∀ j b, C.tape trimOut j b = RawWriter.sourceCell (Fields.word out) j b := by
  let P := trimConfig (Fields.bits x) pos .done out
  have endpos : P.head (1 : Fin 2) = out.length := by
    change ((out.map some).length : Int) = _
    simp
  have body (j : Nat) (hj : j<out.length) : blankBit (P.tape 1 (j:Int)) = false := by
    change (!(P.tape 1 (j:Int) 1)) = false
    rw [trim_output]
    simp [RawWriter.sourceCell,Fields.word,hj]
  have left : blankBit (P.tape 1 (-1)) = true := by
    change (!(P.tape 1 (-1) 1)) = true
    rw [trim_output]
    simp [RawWriter.sourceCell]
  obtain ⟨reset,stop⟩ := RewindWindow.open_recover P 1 blankBit out.length endpos body left
  have a : trimDecider.stopped (Paper7.WordSimulation.MultiTape.run trimTM (trimDecider.initial x) t) := by
    rw [h]; exact trim_done _ _ _
  have b : trimRewind.table[code (read (Paper7.WordSimulation.MultiTape.run trimRewind
      (Sequential.transfer (RewindWindow.glyph .skip) (Paper7.WordSimulation.MultiTape.run
        trimTM (trimDecider.initial x) t)) (out.length+2)))]=none := by rw [h]; exact stop
  obtain ⟨u,limit,done,allDone⟩ := Sequential.stopped_composition trimTM trimRewind
    (RewindWindow.glyph .skip) (fun _ => false) (trimDecider.initial x) t (out.length+2) a b
  refine ⟨u,by omega,done,?_,?_⟩
  · change (Paper7.WordSimulation.MultiTape.run (Sequential.machine trimTM trimRewind
      (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _ => false) (trimDecider.initial x)) u).head 1=0
    rw [allDone,h]
    change (Paper7.WordSimulation.MultiTape.run trimRewind
      (RewindWindow.openEntry P) (out.length+2)).head 1=0
    rw [trimRewind,reset]
    simp [RewindWindow.frame]
  · intro j b
    change (Paper7.WordSimulation.MultiTape.run (Sequential.machine trimTM trimRewind
      (RewindWindow.glyph .skip))
      (Sequential.leftState (fun _ => false) (trimDecider.initial x)) u).tape 1 j b = _
    rw [allDone,h]
    exact (congrArg (fun C => C.tape 1 j b) reset).trans (trim_output (Fields.bits x) pos .done out j b)


open Paper7.NativeDfsControl.Files

theorem cleans_prefix : Prints (fun w : (List Bool) => w) (result .tag) := by
  refine ⟨trimWarm,trimOut,(fun x => Fields.word (result .tag (Fields.bits x))),5,1,?_,?_⟩
  · intro x
    let w := Fields.bits x
    have h : Paper7.WordSimulation.MultiTape.run trimTM (trimDecider.initial x) (w.length+1) =
        trimConfig w w.length .done (result .tag w) := by
      rw [trim_initial]
      simpa using run_trim w [] [] .tag (Or.inl rfl)
    obtain ⟨u,hu,done⟩ := trim_warmed h
    refine ⟨u,?_,done⟩
    have len := result_bound .tag w
    have wx : w.length=x.1 := by cases x; simp [w,Fields.bits]
    simp only [pow_one]
    omega
  · intro w
    simp only [Fields.bits_word]

theorem result_payload (w : (List Bool)) : result .payload w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [result,emit,nextMode,trimDriver,ih]

theorem result_none (w : (List Bool)) (h : classify w = none) :
    result .tag w = [false] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have hs : classify w = none := by cases hh : classify w <;> simp [classify,hh] at h ⊢
      simpa [result,emit,nextMode,trimDriver] using ih hs
    · simp [classify] at h

theorem result_some (w : (List Bool)) (k : Nat) (r : (List Bool)) (h : classify w = some (k,r)) :
    result .tag w = true::r := by
  rw [classify_some _ _ _ h]
  clear h w
  induction k with
  | zero => simpa [result,emit,nextMode,trimDriver] using congrArg (List.cons true) (result_payload r)
  | succ k ih => simpa [List.replicate_succ,result,emit,nextMode,trimDriver] using ih

theorem normalized_eq (w : (List Bool)) : (result .tag w.reverse).reverse = normalized w := by
  cases h : classify w.reverse with
  | none => simp [normalized,h,result_none _ h]
  | some kr =>
    obtain ⟨k,r⟩ := kr
    simp [normalized,h,result_some _ _ _ h]

theorem actual_count_trim : Prints (fun w : (List Bool) => w) normalized := by
  let rev := Paper7.CircuitBlocks.Boundary.Deployment.reverse_file
  exact ((rev.then_ (cleans_prefix.reindex List.reverse)).then_
    (rev.reindex (fun w : List Bool => result .tag w.reverse))).congr normalized_eq

#print axioms step_cell
#print axioms step_end
#print axioms run_trim
#print axioms cleans_prefix
#print axioms normalized_eq
#print axioms actual_count_trim
end SharpETH.PortTrim.CP74



