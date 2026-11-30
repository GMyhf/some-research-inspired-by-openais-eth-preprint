import Paper7.QuadraticVerifierPhysicalRelayRun

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem unary_cell (ns : Fin a→ℕ) (i : Fin (a+1)) (z : ℤ) (h : Fin 8):
    UnaryLoader.tapes (b:=7) ns false i z h=(if hi:i.val<a then if h=7 then UnaryLoader.bit (ns ⟨i.val,hi⟩) z else false else false):=by
  cases i using Fin.lastCases with
  | last=>simp [UnaryLoader.tapes]
  | cast i=>
    have small:i.castSucc.val<a:=i.isLt
    rw [dif_pos small];simp only [UnaryLoader.tapes,Fin.lastCases_castSucc,Bool.false_and]
    cases h using Fin.lastCases with
    | last=>rw [Fin.lastCases_last,if_pos (show Fin.last 7=(7:Fin 8) from rfl)];rfl
    | cast h=>
      have neq:h.castSucc≠(7:Fin 8):=by intro e;have:=congrArg Fin.val e;change h.val=7 at this;omega
      simp [neq]

def initialCell (a : ℕ) (v : Fin 2→ℕ) (m : ℤ→Bool) (i : Fin ((2+a)+2)) (z : ℤ) (h : Fin 8):Bool:=
  if small:i.val<2 then (if h=7 then UnaryLoader.bit (v ⟨i.val,small⟩) z else false)
  else if i.val=(2+a)+1 then (if h=0 then m z else decide (h=1 ∧ z=0)) else false

theorem input_bits (F : Family 2) (v : Fin 2→ℕ) (i : Fin ((2+F.recordPrinter.scratch)+1)) (z : ℤ) (h : Fin 8):
    (F.input v).tape i z h=(if hi:i.val<2 then if h=7 then UnaryLoader.bit (v ⟨i.val,hi⟩) z else false else false):=by
  change UnaryLoader.tapes _ false i z h=_
  rw [unary_cell]
  by_cases wide:i.val<2+F.recordPrinter.scratch
  · rw [dif_pos wide];by_cases lo:i.val<2
    · simp only [rawValues,lo,dif_pos]
    · have empty_:UnaryLoader.bit 0 z=false:=by simp [UnaryLoader.bit]
      simp [rawValues,lo,empty_]
  · have lo:¬i.val<2:=by omega
    rw [dif_neg wide,dif_neg lo]

theorem replay_bits (F : Family 2) (v : Fin 2→ℕ) (m : ℤ→Bool) (i : Fin ((2+F.recordPrinter.scratch)+2)) (z : ℤ) (h : Fin 8):
    (Walsh.Replay.boot (F.input v) m).tape i z h=initialCell F.recordPrinter.scratch v m i z h:=by
  let a:=F.recordPrinter.scratch
  simp only [Walsh.Replay.boot,Sequential.leftState,Walsh.Replay.seed,Placement.fill,Walsh.Replay.front,Placement.Layout.prefix,Walsh.Replay.allTracks,Placement.Layout.refl]
  by_cases hit:i.val<2+a+1
  · rw [dif_pos hit]
    change (F.input v).tape ⟨i.val,hit⟩ z h=_
    rw [input_bits];have forbidden:i.val≠2+F.recordPrinter.scratch+1:=by change i.val≠2+a+1;omega
    simp [initialCell,forbidden]
  · rw [dif_neg hit];change (if i.val=(2+a)+1 then _ else false)=_
    have no:¬i.val<2:=by omega
    simp [initialCell,a,no]

theorem replay_home (F : Family 2) (v : Fin 2→ℕ) (m : ℤ→Bool) (i): (Walsh.Replay.boot (F.input v) m).head i=0:=by
  change ((Walsh.Replay.front _).lookup i).elim 0 (F.input v).head=0
  cases (Walsh.Replay.front _).lookup i <;>rfl

def blank {q k B : ℕ}:Config q k B:=⟨fun _=>false,fun _=>0,fun _ _ _=>false⟩
def budget (a : ℕ):=2+a
def target (a : ℕ):Placement.Layout (budget a+2) (budget a+3):=.prefix (by omega)
def wires (a : ℕ):Fin 4→Fin (budget a+3):=![⟨budget a+2,by omega⟩,0,1,⟨budget a+1,by omega⟩]
theorem wire_inj (a : ℕ):Function.Injective (wires a):=by
  intro i j eq_;have at_:=congrArg Fin.val eq_
  fin_cases i <;>fin_cases j <;>first | rfl | (simp [wires,budget] at at_)
def buffer (a : ℕ):Placement.Layout 4 (budget a+3):=CircuitLanguages.Preparation.injectLayout (wires a) (wire_inj a)
def tracks:Placement.Layout 8 8:=.refl 8
def sourcePort (a : ℕ):=(buffer a).slot 0
def outputPort (F : Family 2):=(target F.recordPrinter.scratch).slot ((Walsh.Replay.rear (budget F.recordPrinter.scratch)).slot 1)

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader.replay_bits

