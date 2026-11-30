import Paper7.NativePhysicalGraphQueryFile
import Paper7.NativePhysicalEdgeFidelity
import Paper7.NativePhysicalOraclePrep

/-! One fixed canonical-count oracle machine on the original
physical graph files. It constructs the public parameters and all
query bytes before the actual count-bit execution and exports the
complete count word for the selected original ring coordinate. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
open Polynomial
open scoped Polynomial

set_option maxHeartbeats 800000 in
theorem coordinate_file (O:Input→ℕ) (sharp:SharpP O) (canonical:CountCompiler.IsCount O):
    ∃c ee m q₀ k₀:ℕ,∃M:Relativized.Machine q₀ k₀,∃out:Fin k₀,∃A b:ℕ,
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B E K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (e:Locations a B E) (Y X:Fin E→Bool)
    (z:Pairs a B) (p:Fin B) (d:Fin a) (g:Fin 64) (β:Address (symbols z d) d.val K) (t:FinitePrecision.Word (a+1))
    (q:Fin ell) (i:Fin (n+1)),2^a≤E+1→Active d.val t→weight (symbols z d) β<w→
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
        count_)) j h:=by
  obtain ⟨D,o,F,c₁,e₁,price,compile⟩:=graph_printed
  obtain ⟨c,e₀,m,q₀,k₀,R,i₀,A₀,b₀,compute⟩:=canonical_file O sharp canonical
  obtain ⟨A,b,join⟩:=before_oracle D o F c₁ e₁ price R (CountBits.oracle O) A₀ b₀
  let M:=Relativized.Handoff.call D o R;let out:=Preparation.slot o i₀
  refine ⟨c,e₀,m,_,_,M,out,A,b,?_⟩
  intro f hm n degree w ell a B E K arg e Y X z p d g β t q i fits active cost
  let P:=fromEdges e;let s:=symbols z d;let L:=P.tile s d.val;let x:=inputBits e z p d g Y X
  let raw:=graphSource f hm degree arg e Y X z p d g β t q.val i.val
  let params:=NativePacketThreshold.values (actual P s w ell n d.val K t p g) q.val i.val
  let pre:=publicFile f hm degree L s β p g (P.order s d.val p g) x arg w.size 5
  let y:=NativeBoolean.ParameterStream.binarySource (by decide:19≤123) params pre
  have image:F raw=y:=compile f hm degree arg e Y X z p d g β t q.val i.val fits
  have inner:=compute f hm degree L s (P.printed s d.val) d.isLt t active β p g (P.order s d.val p g) x arg w.size 5
    (field_bound s β w cost p) (by decide) q i
  obtain ⟨u,fee,count_,correct,stop,head,cells⟩:=inner
  change u≤A₀*(y.1+1)^b₀ at fee
  change R.command (R.execute (CountBits.oracle O) 0 (R.initial y) u)=.halt at stop
  have all_:=join raw u (by rwa [image]) (by rwa [image])
  rw [image] at all_
  obtain ⟨v,bound,halt,port⟩:=all_
  refine ⟨v,bound,count_,correct,halt,(port i₀).1.trans head,?_⟩
  intro j h;exact (congrArg (fun x=>x j h) (port i₀).2).trans (cells j h)
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.coordinate_file
