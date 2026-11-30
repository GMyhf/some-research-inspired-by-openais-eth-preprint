import Paper7.CircuitBlocksLocalScalarPrinter
import Paper7.QuadraticVerifierPhysicalGateCapture

namespace Paper7.CircuitBlocks.Boundary.Scalar
open NativeBinary NativePhysicalSlots.Stream PermissionExposedPairStream
open CircuitLanguages.Preparation WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open QuadraticVerifier.RankReduction.Physical.GateQueries

def select (n base:Term k):FamilyFile.Selection k:=
  let a:=base.up.plus ((Term.constant 2).times index)
  ⟨n,a,a.plus (.constant 1)⟩

theorem selected_sites (n base:Term k) (v:Fin k→ℕ):
    (select n base).pairs v=sites (base.eval v) (n.eval v):=by
  apply List.map_congr_left;intro j _
  simp only [select,Term.plus,Term.eval,Bin.eval,Term.lifted,Term.times_value,index_value]

theorem measured_text (P:Plan k) (U dst:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (pos:0<U.eval v):
    FamilyFile.result (writer P U dst) (select (width U P) dst) v m=text_ (U.eval v) m (dst.eval v) P v:=by
  let ps:=pairs P (U.eval v) m (dst.eval v) v
  have size:ps.length=(width U P).eval v:=by simp only [ps,pairs,List.length_map,List.length_range,width_]
  rw [FamilyFile.result,selected_sites,←size]
  exact (printed _ _ _ (written P U dst v m pos)).trans (chosen P _ m _ v pos)

def P:Term 3:=.var 0
def E:Term 3:=.var 1
def H:Term 3:=.var 2
def script:=plan P E H
def U:=(total P E H).plus (.constant 1)
def family:=writer script U P
def output:=select (width U script) P

theorem value (p ell e L x:ℕ) (fits:x<2^L):
    FamilyFile.result family output ![p,ell,e] (memory (BitStream.low L x []))=word p ell e x:=
  (measured_text script U P _ _ (Nat.zero_lt_succ _)).trans (emitted P E H _ L x fits)

end Paper7.CircuitBlocks.Boundary.Scalar
#print axioms Paper7.CircuitBlocks.Boundary.Scalar.value

