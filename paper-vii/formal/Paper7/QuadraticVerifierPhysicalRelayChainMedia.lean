import Paper7.QuadraticVerifierPhysicalRelayAttached
import Paper7.WordMultiTapeSharedMedia

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages
open Loader

theorem empty_RAM (i : Fin 3) (z : ℤ) (h : Fin 8):medium start i z h=false:=by
  simp [medium,start,contents,extract,NativeBinary.memory,Streaming.sym]

theorem start_cells (F : Family 2) (xs : List Event) (i) (z : ℤ) (h : Fin 8):
    (Loader.initial F xs).tape i z h=if i=sourcePort F.recordPrinter.scratch then letter xs z h else false:=by
  let a:=F.recordPrinter.scratch
  simp only [Loader.initial,Sequential.leftState,hosted,Placement.fill,blank,tracks,Placement.Layout.refl]
  by_cases eq:i=sourcePort a
  · subst i;simp only [a,sourcePort,Placement.Layout.lookup_slot,if_true];rfl
  · rw [if_neg eq];cases hit:(buffer a).lookup i with
    | none=>rfl
    | some t=>
      cases t using Fin.cases with
      | zero=>exact False.elim (eq ((buffer a).slot_lookup _ _ hit).symm)
      | succ t=>change medium start t z h=false;exact empty_RAM t z h

def onePort (j : Fin k):Placement.Layout 1 k where
  slot _:=j
  lookup i:=if i=j then some 0 else none
  lookup_slot:=by intro i;fin_cases i;simp
  slot_lookup:=by intro i t eq_;by_cases h:i=j <;>simp_all

def recv (F : Family 2) (k : ℕ):=Placement.Shared.receiver (budget F.recordPrinter.scratch+3) k
def send (F : Family 2) (o : Fin k):=Placement.Shared.sender (onePort o) (onePort (sourcePort F.recordPrinter.scratch))
def two:Placement.Layout 2 8:=.prefix (by decide)
def stage (F : Family 2) (o : Fin k) (C : Config q k 2):=Placement.fill (send F o) two blank C
def enter (F : Family 2) (o : Fin k) (C : Config q k 2):=Sequential.transfer (Loader.initial F []).register (stage F o C)

theorem sharing (F : Family 2) (o : Fin k) (j):(send F o).lookup ((recv F k).slot j)=
    if j=sourcePort F.recordPrinter.scratch then some o else none:=by
  rw [send,recv,Placement.Shared.overlap]
  by_cases eq:j=sourcePort F.recordPrinter.scratch <;>simp [onePort,eq]

theorem receives (F : Family 2) (o : Fin k) (C : Config q k 2) (xs : List Event) (at0:C.head o=0)
    (bits:∀z b,C.tape o z b=Relativized.RawWriter.sourceCell (Fields.word (binary xs)) z b):
    Placement.restrict (recv F k) tracks (enter F o C)=Loader.initial F xs:=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i
    change (enter F o C).head ((recv F k).slot i)=(Loader.initial F xs).head i
    rw [initial_heads]
    change ((send F o).lookup ((recv F k).slot i)).elim 0 C.head=0
    rw [sharing];split_ifs <;>simp [at0]
  · funext i z h
    change (enter F o C).tape ((recv F k).slot i) z (tracks.slot h)=(Loader.initial F xs).tape i z h
    rw [start_cells];simp only [enter,Sequential.transfer,stage,Placement.fill,blank,sharing,tracks,Placement.Layout.refl]
    by_cases src:i=sourcePort F.recordPrinter.scratch
    · rw [if_pos src,if_pos src]
      fin_cases h <;>simp [two,Placement.Layout.prefix,Loader.letter,bits]
    · simp [src]

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Chain.receives

