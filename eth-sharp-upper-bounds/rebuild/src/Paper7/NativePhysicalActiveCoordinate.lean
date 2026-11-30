import Paper7.NativePhysicalCanonicalCoordinate
import Paper7.NativePhysicalActiveGrid

/-! At the original active D1 scales, the entire selected-coordinate
machine runs without an independent packet-width bound. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open Polynomial
open scoped Polynomial

set_option maxHeartbeats 800000 in
theorem active_coordinate (O:Input→ℕ) (sharp:SharpP O) (canonical:CountCompiler.IsCount O):
    ∃c ee m q₀ k₀:ℕ,∃M:Relativized.Machine q₀ k₀,∃out:Fin k₀,∃A b:ℕ,
    ∀(scale delta depth:ℕ),0<(scale/delta).log2→
    let a:=NativePrinted.exponent (scale/delta).log2 depth
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64) (β:Address (symbols z d) d.val K) (t:FinitePrecision.Word (a+1))
    (q:Fin ell) (i:Fin (n+1)),NativePrinted.leafThreshold scale (scale/delta).log2<E→Active d.val t→weight (symbols z d) β<w→
    let P:=fromEdges e;let s:=symbols z d;let L:=P.tile s d.val;let x:=inputBits e z p d g Y X
    let raw:=graphSource f hm degree arg e Y X z p d g β t q.val i.val
    let params:=NativePacketThreshold.values (actual P s w ell n d.val K t p g) q.val i.val
    let pre:=publicFile f hm degree L s β p g (P.order s d.val p g) x arg w.size 5
    ∃u≤A*(raw.1+1)^b,∃count_:ℕ,
      (count_:FinitePrecision.Word w)=NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
        (SelectedPacket.entry L s d.isLt t arg β p g x) ∧
      let S:=M.execute (CountBits.oracle O) 0 (M.initial raw) u
      M.command S=.halt ∧ S.head out=0 ∧
      ∀j h,S.tape out j h=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field
        (((NativeBoolean.BinaryCode.query (NativeFamilyClosedQuery.closed NativePacketPublicSource.family privateT flagT c ee params pre)).1+2)^m+1)
        count_)) j h :=by
  obtain ⟨c,ee,m,q₀,k₀,M,out,A,b,run_⟩:=coordinate_file O sharp canonical
  refine ⟨c,ee,m,q₀,k₀,M,out,A,b,?_⟩
  intro scale delta depth pos
  dsimp only
  intro f hm n degree w ell B E K arg edges Y X z p d g β t q i active keep good
  have grid:2^(NativePrinted.exponent (scale/delta).log2 depth)≤E:=(active_grid scale delta depth E pos active).2.2
  exact run_ f hm degree arg edges Y X z p d g β t q i (grid.trans (Nat.le_succ _)) keep good

end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.active_coordinate
