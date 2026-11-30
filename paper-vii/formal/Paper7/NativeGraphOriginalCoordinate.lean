import Paper7.NativeGraphQueryOriginal
import Paper7.NativePhysicalActiveCoordinate

/-! One fixed canonical O1 machine starts on the original bare
incidences and ring/address bytes. It computes the graph-dependent
layout, constructs the complete canonical query and returns its actual
full count word. The original projected coordinate is its residue. -/
namespace Paper7.NativeGraphQuery
open NativeGraphLabels NativeGraphMeasure NativeGraphTrial NativeGraphWriter NativePhysicalSlots.Packing NativePhysicalSlots NativePhysicalSlots.File
open NativeBinary ModeLabels SelectedRows NativePackets NativePacketPublicSource FinitePrecision
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter Public
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages Polynomial
open scoped Polynomial

set_option maxHeartbeats 800000 in
theorem active_original (O:Input→ℕ) (sharp:SharpP O) (canonical:CountCompiler.IsCount O):
    ∃c ee m q₀ k₀:ℕ,∃M:Relativized.Machine q₀ k₀,∃out:Fin k₀,∃A b:ℕ,
    ∀(scale delta depth:ℕ),0<delta→6≤(scale/delta).log2→
    let a:=NativePrinted.exponent (scale/delta).log2 depth
    ∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell E V B K:ℕ} (arg:NativeWords.Word (NativeOrder.Coeff f ell) w) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (p:Fin (packets (graphTag x y a))) (d:Fin a) (g:Fin 64) (β:Address (symbols (labels (graphTag x y a)) d) d.val K)
    (t:FinitePrecision.Word (a+1)) (q:Fin ell) (i:Fin (n+1)),
    NativePrinted.leafThreshold scale (scale/delta).log2<E→
    (∀j,Fintype.card {e:Fin E//x e=j}≤NativePhysicalSlots.Packing.degree scale delta)→
    (∀j,Fintype.card {e:Fin E//y e=j}≤NativePhysicalSlots.Packing.degree scale delta)→
    Active d.val t→weight (symbols (labels (graphTag x y a)) d) β<w→
    let tag:=graphTag x y a;let e:=Packing.placement tag;let z:=labels tag
    let P:=fromEdges e;let s:=symbols z d;let L:=P.tile s d.val;let bits:=inputBits e z p d g Y X
    let raw:=original f hm degree arg x y Y X p d g β t q.val i.val
    let params:=NativePacketThreshold.values (actual P s w ell n d.val K t p g) q.val i.val
    let pre:=publicFile f hm degree L s β p g (P.order s d.val p g) bits arg w.size 5
    ∃u≤A*(raw.1+1)^b,∃count_:ℕ,
      (count_:FinitePrecision.Word w)=NativeCount.coordinate (NativeOrder.twoBasis hm (by omega) ell) w ((finCongr degree).symm i,q)
        (SelectedPacket.entry L s d.isLt t arg β p g bits) ∧
      let S:=M.execute (CountBits.oracle O) 0 (M.initial raw) u
      M.command S=.halt ∧ S.head out=0 ∧
      ∀j h,S.tape out j h=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field
        (((NativeBoolean.BinaryCode.query (NativeFamilyClosedQuery.closed NativePacketPublicSource.family privateT flagT c ee params pre)).1+2)^m+1)
        count_)) j h:=by
  obtain ⟨D,o,F,c₁,e₁,price,compile⟩:=physical_source
  obtain ⟨c,ee,m,q₀,k₀,R,i₀,A₀,b₀,compute⟩:=active_coordinate O sharp canonical
  obtain ⟨A,b,join⟩:=before_oracle D o F c₁ e₁ price R (CountBits.oracle O) A₀ b₀
  let M:=Relativized.Handoff.call D o R;let out:=Preparation.slot o i₀
  refine ⟨c,ee,m,_,_,M,out,A,b,?_⟩
  intro scale delta depth pos big
  dsimp only
  intro f hm n degree w ell E V B K arg x y Y X p d g β t q i active dl dr on budget_
  let a:=NativePrinted.exponent (scale/delta).log2 depth;let tag:=graphTag x y a;let e:=Packing.placement tag;let z:=labels tag
  let raw:=original f hm degree arg x y Y X p d g β t q.val i.val
  let dest:=graphSource f hm degree arg e Y X z p d g β t q.val i.val
  obtain ⟨_,size,_,_,_⟩:=packed x y scale delta depth pos big active dl dr
  have density:packets tag≤3*E:=(Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)).trans size
  have grid:=active_grid scale delta depth E (by omega) active
  have W_:W a≤E+1:=by
    have hold:W a≤64^(2*a):=Nat.pow_le_pow_right (by decide:0<64) (by omega)
    exact (hold.trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos a)).trans grid.2.1)).trans (Nat.le_succ _)
  have written:F raw=dest:=compile f hm degree arg x y Y X p d g β t q.val i.val W_ density
  have inner:=compute scale delta depth (by omega) f hm degree arg e Y X z p d g β t q i active on budget_
  obtain ⟨t₀,fee,count_,correct,stop,head,cells⟩:=inner
  change t₀≤A₀*(dest.1+1)^b₀ at fee
  change R.command (R.execute (CountBits.oracle O) 0 (R.initial dest) t₀)=.halt at stop
  have all_:=join raw t₀ (by rwa [written]) (by rwa [written])
  rw [written] at all_;obtain ⟨time,charge,halt,port⟩:=all_
  refine ⟨time,charge,count_,correct,halt,(port i₀).1.trans head,?_⟩
  intro j h;exact (congrArg (fun x=>x j h) (port i₀).2).trans (cells j h)

end Paper7.NativeGraphQuery
#print axioms Paper7.NativeGraphQuery.active_original
