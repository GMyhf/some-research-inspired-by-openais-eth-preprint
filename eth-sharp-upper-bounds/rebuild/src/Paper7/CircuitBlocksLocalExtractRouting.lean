import Paper7.CircuitBlocksLocalExtractPasses
import Paper7.CircuitBlocksLocalExtractSpace
import Paper7.QuadraticVerifierPhysicalRelayChainMedia

namespace Paper7.CircuitBlocks.Boundary.EntryExtract
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical
open Relay.Chain Placement.Shared

def srcLayout (o:Fin k):=sender (onePort o) (onePort (0:Fin 3))
def bitLayout (b:Fin B):=sender (onePort b) (onePort (0:Fin 2))
def host (o:Fin k) (h:Fin B) (C:Config q k B):=Placement.fill (srcLayout o) (bitLayout h) Relay.Loader.blank C
def receive (o:Fin k) (h:Fin B) (C:Config q k B):=Sequential.transfer (PairMedia.glyph 0) (host o h C)
def outside (o:Fin k) (h:Fin B) (M:Machine q k B):=Placement.machine (srcLayout o) (bitLayout h) M
def inside (k B:ℕ):=Placement.machine (receiver 3 k) (receiver 2 B) device
def joint (o:Fin k) (h:Fin B) (M:Machine q k B):=Sequential.machine (outside o h M) (inside k B) (PairMedia.glyph 0)
def begin_ (o:Fin k) (h:Fin B) (C:Config q k B):=Sequential.leftState (PairMedia.glyph 0) (host o h C)
def sharedBit (mem:ℤ→Bool):Cell:=fun z i=>if i=0 then mem z else false

theorem receives (o:Fin k) (h:Fin B) (C:Config q k B) (pos:C.head o=0):
    Placement.restrict (receiver 3 k) (receiver 2 B) (receive o h C)=boot (sharedBit (fun z=>C.tape o z h)):=by
  let P:=onePort o;let Q:=onePort (0:Fin 3);let U:=onePort h;let V:=onePort (0:Fin 2)
  let A:=Placement.Shared.view P Q U V (PairMedia.glyph 0) Relay.Loader.blank C
  change A=boot _
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i
    have read_:=Placement.Shared.head P Q U V (PairMedia.glyph 0) Relay.Loader.blank C i
    change A.head i=_ at read_;apply read_.trans;fin_cases i <;>simp +decide [Q,P,onePort,PairMedia.heads,Relay.Loader.blank,pos]
  · funext i z b
    have read_:=Placement.Shared.cell P Q U V (PairMedia.glyph 0) Relay.Loader.blank C i z b
    change A.tape i z b=_ at read_;apply read_.trans;fin_cases i <;>fin_cases b <;>rfl

theorem zero_heads (o:Fin k) (h:Fin B) (C:Config q k B) (zero:∀i,C.head i=0):∀i,(host o h C).head i=0:=by
  intro i;change ((srcLayout o).lookup i).elim 0 C.head=0;cases (srcLayout o).lookup i <;>simp [zero]

end Paper7.CircuitBlocks.Boundary.EntryExtract
#print axioms Paper7.CircuitBlocks.Boundary.EntryExtract.receives

