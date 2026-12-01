import CrosswalkLayout
import CrosswalkResources
import FileCallHalt
import OutputFinish
import NativeInputSetup

namespace SharpETH.Crosswalk.Full
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Relativized Paper7.ReductionLanguages
open Paper7.NativeDfsControl.Routines Paper7.NativeDfsControl
open Turing
open SharpETH.Crosswalk.Native SharpETH.Crosswalk.Layout SharpETH.Crosswalk.Stitch
noncomputable section

def valLane (R : Routine) : Fin (R.device.k * 2) := finProdFinEquiv (R.out, 0)
def preLane (R : Routine) : Fin (R.device.k * 2) := finProdFinEquiv (R.out, 1)
def valSeed (R : Routine) : Fin (R.device.k * 2) := finProdFinEquiv (inputSeed R, 0)
def preSeed (R : Routine) : Fin (R.device.k * 2) := finProdFinEquiv (inputSeed R, 1)

theorem lanes_different (R : Routine) : valLane R ≠ preLane R := by
  intro h
  have e := congrArg Prod.snd (finProdFinEquiv.injective h)
  exact (by decide : (0 : Fin 2) ≠ 1) e

def ports (R : Routine) : Ports (hardware R) Finish.machine :=
  ⟨R.device.k * 2 + 2, keep, finishOn (valLane R) (preLane R) (lanes_different R)⟩

abbrev joinedNative (R : Routine) := joined (hardware R) Finish.machine (ports R)
def flagPort (R : Routine) : Fin (joinedNative R).tapeCount := keep (preSeed R)
def target (R : Routine) := Setup.prepend (joinedNative R) (flagPort R)
def finalCount (R : Routine) : Fin (target R).tapeCount := countSlot (R.device.k*2)
def finalAnswer (R : Routine) : Fin (target R).tapeCount := answerSlot (R.device.k*2)

theorem flag_distinct (R : Routine) : flagPort R ≠ (joinedNative R).inputTape := by
  intro h
  have e : preSeed R = valSeed R := keep.injective h
  have e' := congrArg Prod.snd (finProdFinEquiv.injective e)
  exact (by decide : (1 : Fin 2) ≠ 0) e'

def readyHost (R : Routine) (x : List Bool)
    (l u : Fin (joinedNative R).tapeCount → Int) :=
  Setup.ready (joinedNative R) (flagPort R) x l u

def localReady (R : Routine) (x : List Bool)
    (l u : Fin (joinedNative R).tapeCount → Int) : LocatedCfg (hardware R) where
  config := ⟨.inr (hardware R).start, fun i => (readyHost R x l u).config.tapes (keep i)⟩
  position i := (readyHost R x l u).position (keep i)
  lower i := l (keep i)
  upper i := u (keep i)

theorem ready_view (R : Routine) (x : List Bool) (l u : Fin (joinedNative R).tapeCount → Int) :
    LeftView (ports R) (localReady R x l u) (readyHost R x l u) :=
  ⟨rfl,fun _ => rfl,fun _ => rfl⟩

theorem phys_file {v p : Finish.T} (w : List Bool)
    (hp : ∀ z : Int, (p.nth z).getD false = RawWriter.sourceCell (Fields.word w) z 1)
    (hv : ∀ z : Int, (v.nth z).getD false = RawWriter.sourceCell (Fields.word w) z 0) :
    Finish.File v p w := by
  apply Finish.file_of_coordinates
  · intro j hj
    rw [hp]
    by_cases e : j < w.length
    · simp [RawWriter.sourceCell, Fields.word, e]
    · simp [RawWriter.sourceCell, Fields.word, e]
  · intro j hj
    rw [hv]
    simp [RawWriter.sourceCell, Fields.word, hj]

theorem clean_fresh_count (R : Routine) (x : List Bool)
    (l u : Fin (joinedNative R).tapeCount → Int) :
    (readyHost R x l u).config.tapes (countSlot (R.device.k*2)) = Setup.blank := by
  have h := count_is_fresh (R.device.k*2)
  have h1 : countSlot (R.device.k*2) ≠ (joinedNative R).inputTape :=
    fun eq => h ⟨valSeed R,eq.symm⟩
  have h2 : countSlot (R.device.k*2) ≠ flagPort R :=
    fun eq => h ⟨preSeed R,eq.symm⟩
  simp [readyHost, Setup.ready, Setup.banks, h1, h2]
theorem clean_fresh_answer (R : Routine) (x : List Bool)
    (l u : Fin (joinedNative R).tapeCount → Int) :
    (readyHost R x l u).config.tapes (answerSlot (R.device.k*2)) = Setup.blank := by
  have h := answer_is_fresh (R.device.k*2)
  have h1 : answerSlot (R.device.k*2) ≠ (joinedNative R).inputTape :=
    fun eq => h ⟨valSeed R,eq.symm⟩
  have h2 : answerSlot (R.device.k*2) ≠ flagPort R :=
    fun eq => h ⟨preSeed R,eq.symm⟩
  simp [readyHost, Setup.ready, Setup.banks, h1, h2]

theorem suffix_file (R : Routine) (x y : List Bool) (t W : Nat)
    (rt : R.takes x y t W) (l u : Fin (joinedNative R).tapeCount → Int)
    (init : initial R (Fields.word x) (localReady R x l u)) :
    ∃ (n : Nat) (f : LocatedCfg (joinedNative R)),
      n ≤ block R.device.k * t + R.device.k * 2 + 1 + (5 * y.length + 5) ∧
      Trace (locatedStep (joinedNative R)) n (readyHost R x l u) f ∧
      f.config.state = .inl (y.any id) ∧
      f.config.tapes (countSlot (R.device.k*2)) = Tape.mk₁ (y.map some) ∧
      f.config.tapes (answerSlot (R.device.k*2)) = Tape.mk₁ [some (y.any id)] ∧
      PrefixRadius (W + block R.device.k + (5 * y.length + 5)) n (readyHost R x l u) := by
  obtain ⟨tm, tmCap, a, ar, stopped, _, cells, ab⟩ :=
    filecall_complete R (Fields.word x) (Fields.word y) t W rt _ init
  have lv := ready_view R x l u
  obtain ⟨m, mr, mv, unaffected⟩ := lift_left_framed (ports R) ar lv
  let o := rightEntry (ports R) m
  let v := o.config.tapes (0 : Fin 4)
  let p := o.config.tapes (1 : Fin 4)
  have ee0 : v = a.config.tapes (valLane R) := by
    change m.config.tapes (finishOn (valLane R) (preLane R) (lanes_different R) 0) = _
    rw [finish_value]
    exact mv.2.1 (valLane R)
  have ee1 : p = a.config.tapes (preLane R) := by
    change m.config.tapes (finishOn (valLane R) (preLane R) (lanes_different R) 1) = _
    rw [finish_presence]
    exact mv.2.1 (preLane R)
  have eq2 : o.config.tapes (2 : Fin 4) = Setup.blank := by
    change m.config.tapes (finishOn (valLane R) (preLane R) (lanes_different R) 2) = _
    rw [finish_count]
    exact ((unaffected _ (count_is_fresh _)).1).trans (clean_fresh_count R x l u)
  have eq3 : o.config.tapes (3 : Fin 4) = Setup.blank := by
    change m.config.tapes (finishOn (valLane R) (preLane R) (lanes_different R) 3) = _
    rw [finish_answer]
    exact ((unaffected _ (answer_is_fresh _)).1).trans (clean_fresh_answer R x l u)
  have file : Finish.File v p y := phys_file y (by rw [ee1]; exact cells 1)
    (by rw [ee0]; exact cells 0)
  have conf : o.config = Finish.live (.scan false) ⟨v,p,Finish.cursor [] [],Finish.cursor [] []⟩ := by
    let bank : Finish.Bank := ⟨v,p,Finish.cursor [] [],Finish.cursor [] []⟩
    have hbank : o.config.tapes = bank.tapes := by
      funext j
      change Fin 4 at j
      fin_cases j
      · rfl
      · rfl
      · exact eq2
      · exact eq3
    change (⟨.inr Finish.machine.start,o.config.tapes⟩ : Finish.machine.Cfg) =
      ⟨.inr Finish.machine.start,bank.tapes⟩
    rw [hbank]
  obtain ⟨v',p',orr⟩ := Finish.output_trace v p y file
  rw [← conf] at orr
  obtain ⟨ofin, ofr, ofcfg⟩ := locatedTrace_lift (c:=o) orr
  have hand := handoff (ports R) mv stopped
  obtain ⟨f, fr, fv⟩ := lift_right (ports R) ofr hand
  have cleanHeads : Stitch.Radius (W + block R.device.k) (readyHost R x l u) := by
    intro i
    change -(↑(W + block R.device.k) : Int) ≤ (0 : Int) ∧
      (0 : Int) ≤ ((W + block R.device.k : Nat) : Int)
    omega
  have ml := left_prefix_radius (ports R) ar lv cleanHeads ab
  have wr : PrefixRadius (W + block R.device.k + (5 * y.length + 5))
      (5 * y.length + 5) o := by
    intro j d hj hd i
    have h0 := ml tm m le_rfl mr ((ports R).second i)
    have view : o.position i = m.position ((ports R).second i) := rfl
    obtain ⟨ha,hb⟩ := Finish.output_prefix_radius j y.length hd hj i
    rw [view] at ha hb
    obtain ⟨hlo,hhi⟩ := h0
    change -(↑(W + block R.device.k + (5 * y.length + 5)) : Int) ≤ d.position i ∧
      d.position i ≤ ((W + block R.device.k + (5 * y.length + 5) : Nat) : Int)
    omega
  have mono {M : PrimitiveMachine} {B C : Nat} (d : LocatedCfg M)
      (h : Stitch.Radius B d) (hle : B ≤ C) : Stitch.Radius C d := by
    intro i
    obtain ⟨lo,hi⟩ := h i
    omega
  have big {j : Nat} {d : LocatedCfg (joinedNative R)} (hj : j ≤ tm)
      (dtr : Trace (locatedStep (joinedNative R)) j (readyHost R x l u) d) :
      Stitch.Radius (W + block R.device.k + (5 * y.length + 5)) d :=
    mono d (ml j d hj dtr) (Nat.le_add_right _ _)
  have off := right_prefix_radius (ports R) ofr hand (big le_rfl mr) wr
  refine ⟨tm + (5 * y.length + 5), f, by omega, mr.trans fr,?_,?_,?_,?_⟩
  · rw [fv.1, ofcfg]
    rfl
  · have hh := fv.2.1 (2 : Fin 4)
    change f.config.tapes (finishOn (valLane R) (preLane R) (lanes_different R) 2) = _ at hh
    rw [finish_count,ofcfg] at hh
    exact hh
  · have hh := fv.2.1 (3 : Fin 4)
    change f.config.tapes (finishOn (valLane R) (preLane R) (lanes_different R) 3) = _ at hh
    rw [finish_answer,ofcfg] at hh
    exact hh
  · exact trace_prefix_bound_trans mr (fun _ _ => big) off


/-- Same-run, official-model realization of an ordinary standard-file routine.
All costs include the real input initialization and final answer-tape writes. -/
theorem run_of_initial (R : Routine) (x y : List Bool) (t W : Nat)
    (rt : R.takes x y t W)
    (init : ∀ l u, initial R (Fields.word x) (localReady R x l u)) :
    ∃ (n : Nat) (f : LocatedCfg (target R)),
      n ≤ block R.device.k * t + 5*x.length + 5*y.length + R.device.k*2 + 8 ∧
      Trace (locatedStep (target R)) n (locatedInit (target R) x) f ∧
      f.config.state = .inl (y.any id) ∧
      f.config.tapes (finalCount R) = Tape.mk₁ (y.map some) ∧
      f.config.tapes (finalAnswer R) = Tape.mk₁ [some (y.any id)] ∧
      ∀ j c, j ≤ n → Trace (locatedStep (target R)) j (locatedInit (target R) x) c →
        visitedSpace c ≤ (target R).tapeCount *
          (2*(W + block R.device.k + (5*y.length+5) + (5*x.length+2)) + 1) + (x.length-1) := by
  obtain ⟨l,u,pref,_⟩ := Setup.prepare_ready (joinedNative R) (flagPort R) (flag_distinct R) x
  obtain ⟨n,f,ht,hr,halt,count,ans,bounds⟩ := suffix_file R x y t W rt l u (init l u)
  let B := W + block R.device.k + (5*y.length+5) + (5*x.length+2)
  let S := Setup.embed (flagPort R) (readyHost R x l u)
  have suffix := Setup.embed_trace (flagPort R) hr
  have preBounds : PrefixRadius B (5*x.length+2) (locatedInit (target R) x) := by
    intro j c hj h i
    have hb := locatedTrace_position_bounds h i
    simp only [locatedInit, zero_sub, zero_add] at hb
    unfold B
    change -(↑(W + block R.device.k + (5*y.length+5) + (5*x.length+2)) : Int) ≤ c.position i ∧
      c.position i ≤ ((W + block R.device.k + (5*y.length+5) + (5*x.length+2) : Nat) : Int)
    omega
  have suffBounds : PrefixRadius B n S := by
    intro j c hj h i
    obtain ⟨d,dr⟩ := trace_prefix_exists hr hj
    have e := trace_same_length_unique h (Setup.embed_trace (flagPort R) dr)
    subst c
    have hd := bounds j d hj dr i
    change -(B : Int) ≤ d.position i ∧ d.position i ≤ (B : Int)
    unfold B
    omega
  let total := 5*x.length+2+n
  have radius : PrefixRadius B total (locatedInit (target R) x) :=
    trace_prefix_bound_trans pref preBounds suffBounds
  refine ⟨total, Setup.embed (flagPort R) f, by dsimp [total]; omega, pref.trans suffix,?_,count,ans,?_⟩
  · change f.config.state.map id _ = .inl (y.any id)
    rw [halt]
    rfl
  · exact SharpETH.Crosswalk.space_of_prefix_radius (target R) x total B radius


theorem localReady_is_installed (R : Routine) (x : List Bool)
    (l u : Fin (joinedNative R).tapeCount → Int) :
    initial R (Fields.word x) (localReady R x l u) := by
  have eq_v (i : Fin (hardware R).tapeCount) :
      keep i = (joinedNative R).inputTape ↔ i = (hardware R).inputTape :=
    keep.injective.eq_iff
  have eq_f (i : Fin (hardware R).tapeCount) :
      keep i = flagPort R ↔ i = Setup.presenceIndex R := keep.injective.eq_iff
  have tapesEq : (fun i => (readyHost R x l u).config.tapes (keep i)) =
      Setup.banks (hardware R) (Setup.presenceIndex R) (Tape.mk₁ (x.map some))
        (Tape.mk₁ ((Setup.ones x).map some)) Setup.blank := by
    funext i
    change Setup.banks (joinedNative R) (flagPort R) _ _ Setup.blank (keep i) =
      Setup.banks (hardware R) (Setup.presenceIndex R) _ _ Setup.blank i
    unfold Setup.banks
    by_cases hv : i = (hardware R).inputTape
    · exact (if_pos ((eq_v i).2 hv)).trans (if_pos hv).symm
    · have hl : ¬ keep i = (joinedNative R).inputTape := fun a => hv ((eq_v i).1 a)
      refine ((if_neg hl).trans ?_).trans (if_neg hv).symm
      by_cases hp : i = Setup.presenceIndex R
      · exact (if_pos ((eq_f i).2 hp)).trans (if_pos hp).symm
      · have hb : ¬ keep i = flagPort R := fun a => hp ((eq_f i).1 a)
        exact (if_neg hb).trans (if_neg hp).symm
  exact ⟨_, Setup.ready_rep R x, rfl, tapesEq, rfl⟩

theorem primitive_file (R : Routine) (x y : List Bool) (t W : Nat)
    (rt : R.takes x y t W) :
    ∃ (n : Nat) (f : LocatedCfg (target R)),
      n ≤ block R.device.k * t + 5*x.length + 5*y.length + R.device.k*2 + 8 ∧
      Trace (locatedStep (target R)) n (locatedInit (target R) x) f ∧
      f.config.state = .inl (y.any id) ∧
      f.config.tapes (finalCount R) = Tape.mk₁ (y.map some) ∧
      f.config.tapes (finalAnswer R) = Tape.mk₁ [some (y.any id)] ∧
      ∀ j c, j ≤ n → Trace (locatedStep (target R)) j (locatedInit (target R) x) c →
        visitedSpace c ≤ (target R).tapeCount *
          (2*(W + block R.device.k + (5*y.length+5) + (5*x.length+2)) + 1) + (x.length-1) :=
  run_of_initial R x y t W rt (localReady_is_installed R x)


end
end SharpETH.Crosswalk.Full
#print axioms SharpETH.Crosswalk.Full.suffix_file

#print axioms SharpETH.Crosswalk.Full.run_of_initial

#print axioms SharpETH.Crosswalk.Full.primitive_file
