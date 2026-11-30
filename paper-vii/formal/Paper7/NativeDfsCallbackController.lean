import Paper7.NativeDfsCallbackTravel
import Paper7.NativeDfsExchangePlacement
import Paper7.NativeDfsExchangeReady

/-! One controller and one actual fixed-origin callee share tapes.
The call is entered precisely when the data status bit is zero.
After return, the controller moves the entire new file back onto
the original input tape before inspecting its next status bit. -/
namespace Paper7.NativeDfsControl.Exchange.Controller
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation FiniteControl ReductionLanguages
open CircuitLanguages.Preparation.Scratch CircuitLanguages.Preparation.Scratch.Map
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def host (k:ℕ):=Placement.machine (ports k) (.refl 2) real
def pc (p:Mode):Fin 7→Bool:=FiniteControl.registers p emptyRegs
def wiring (D:Decider) (o:Fin D.k):Subroutine.Interface 7 (FixedOrigin.binary D o).q where
  calling a:=a issue
  calleeControl _ :=(FixedOrigin.binary D o).control
  resume _ _:=pc stamp
def table (D:Decider) (o:Fin D.k):=Subroutine.machine (wiring D o) (host D.k) (FixedOrigin.binary D o).machine
def stage (k:ℕ) (p:Mode) (x y:Bits):=large k (state p 0 (atHome x y))
def device (D:Decider) (o:Fin D.k):Decider:=
  ⟨_,_,table D o,Sequential.registers false (pc start) (fun _=>false),0⟩
def output (D:Decider) (o:Fin D.k):Fin (device D o).k:=slot D.k 0

theorem free_cell (z:ℤ) (b:Fin 2):cell [] z b=false:=by
  by_cases g:z<0;exact negative _ g b;exact past _ (by simp;omega) b
theorem uploaded (k:ℕ) (x:Bits) (i:Fin (size_ k)) (z:ℤ) (b:Fin 2):
    filePair x [] i z b=if i.val=0 then cell x z b else false:=by
  simp only [filePair,free_cell,ite_self]

theorem boot (D:Decider) (o:Fin D.k) (x:Bits):
    (device D o).initial (Fields.word x)=Sequential.leftState (fun _=>false) (stage D.k start x []):=by
  apply config_ext
  · rfl
  · exact (large_head D.k start x []).symm
  · funext i z b;rw [source_cells]
    change _=(large D.k (state start 0 (atHome x []))).tape i z b
    rw [large_tape,uploaded];rfl

theorem transferred (D:Decider) (o:Fin D.k) (x:Bits):
    Subroutine.enter (wiring D o) (stage D.k issue x [])=(FixedOrigin.binary D o).initial (Fields.word x):=by
  apply config_ext
  · rfl
  · exact large_head D.k issue x []
  · funext i z b;rw [source_cells]
    change (large D.k (state issue 0 (atHome x []))).tape i z b=_
    rw [large_tape,uploaded];rfl

theorem placed_stop (k:ℕ) (f:Bool) (x y:Bits):
    (host k).table[code (read (stage k (verdict f) x y))]=none:=by
  rw [host,Placement.fetched,show Placement.restrict (ports k) (.refl 2) (stage k (verdict f) x y)=_ from Placement.restrict_fill ..,
    checked_stop f,Option.map_none]

theorem backed (D:Decider) (o:Fin D.k) (x y:Bits) (r:Fin 7→Bool) (S:Config (FixedOrigin.binary D o).q (size_ D.k) 2)
    (heads:S.head=fun _=>0)
    (media:∀i z b lane,S.tape (TrackPairs.index (layout D.k i) lane) z b=
      if lane=(0:Fin 2) then FixedOrigin.bytes x y i z b else false):
    Subroutine.leave (wiring D o) r S=stage D.k stamp x y:=by
  apply config_ext
  · rfl
  · exact heads.trans (large_head D.k stamp x y).symm
  · funext i z b
    change S.tape i z b=(large D.k (state stamp 0 (atHome x y))).tape i z b
    rw [large_tape]
    let j:=TrackPairs.coordinates (a:=2+(D.k+D.k)) (b:=2) i
    let g:=(layout D.k).symm j.1
    have physical:TrackPairs.index (layout D.k g) j.2=i:=by
      dsimp only [g];rw [Equiv.apply_symm_apply];exact TrackPairs.index_coordinates i
    rw [←physical];exact (media g z b j.2).trans (ordinary_tape D.k x y g j.2 z b)

end Paper7.NativeDfsControl.Exchange.Controller
#print axioms Paper7.NativeDfsControl.Exchange.Controller.backed
