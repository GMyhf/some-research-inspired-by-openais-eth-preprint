import Paper7.QuadraticVerifierPhysicalReplaySpace
import Paper7.WordMultiTapePlacedState

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open WordSimulation.MultiTape Interpreter RecordSource StreamCode CounterCode.Stmt.Emitter

def front (k : ℕ):Placement.Layout (k+1) (k+2):=.prefix (by omega)
def rear (k : ℕ):Placement.Layout 2 (k+2) where
  slot i:=⟨k+i.val,by have:=i.isLt;omega⟩
  lookup j:=if h:k≤j.val then some ⟨j.val-k,by have:=j.isLt;omega⟩ else none
  lookup_slot:=by intro i;simp
  slot_lookup:=by
    intro j i h;split at h
    · have eq:=congrArg Fin.val (Option.some.inj h);apply Fin.ext;change k+i.val=j.val;dsimp only at eq;omega
    · contradiction

def allTracks:Placement.Layout 8 8:=.refl 8
def low:Placement.Layout 7 8:=.prefix (by decide)

def background (q k : ℕ) (m : ℤ→Bool):Config q (k+2) 8:=
  ⟨fun _=>false,fun _=>0,fun t z h=>if t.val=k+1 then if h=0 then m z else decide (h=1 ∧ z=0) else false⟩

def dispatch:=pack home
def left (G : Machine q (k+1) 8):=Placement.machine (front k) allTracks G
def right (k : ℕ):=Placement.machine (rear k) low hardware
def physical (G : Machine q (k+1) 8):=Sequential.machine (left G) (right k) dispatch
def seed (C : Config q (k+1) 8) (m : ℤ→Bool):=Placement.fill (front k) allTracks (background q k m) C
def boot (C : Config q (k+1) 8) (m : ℤ→Bool):=Sequential.leftState dispatch (seed C m)

theorem selected_front (k : ℕ) (i : Fin 2):(front k).lookup ((rear k).slot i)=if i=0 then some (Fin.last k) else none:=by
  by_cases z:i=0
  · subst i;simp [front,rear,Placement.Layout.prefix,Fin.ext_iff]
  · have forbidden:¬k+i.val<k+1:=by have nz:i.val≠0:=fun h=>z (Fin.ext h);omega
    simp [front,rear,Placement.Layout.prefix,z,forbidden]

theorem handoff (R : Config q (k+1) 8) (rs : List Row) (m : ℤ→Bool) (ending:R.head (Fin.last k)=(text rs).length)
    (data:∀z j,R.tape (Fin.last k) z (Fin.castSucc j)=Printer.symbol (source rs z) j):
    Placement.restrict (rear k) low (Sequential.transfer dispatch (seed R m))=deposit rs m:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change ((front k).lookup ((rear k).slot i)).elim 0 R.head=_
    rw [selected_front];fin_cases i
    · simpa only [if_pos rfl,Option.elim_some] using ending
    · rfl
  · funext i z j
    simp only [Sequential.transfer,seed,Placement.fill,allTracks,Placement.Layout.refl,selected_front]
    fin_cases i
    · exact data z j
    · change (if k+(1:Fin 2).val=k+1 then if (low.slot j)=0 then m z else decide (low.slot j=1 ∧ z=0) else false)=ramCell m z j
      have e0:low.slot j=0 ↔ j=0:=by fin_cases j <;>decide
      have e1:low.slot j=1 ↔ j=1:=by fin_cases j <;>decide
      simp only [Fin.val_one,if_true,e0,e1,ramCell]

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Replay.handoff

