import Paper7.NativeGraphPrintedSymbols
import Paper7.NativeGraphPacketCoordinates

/-! A single physical printer writes the entire occupied-edge and
packet-label source. The emitted public dimensions include the packet
count it recovers from the actual maximum, rather than an advised count. -/
namespace Paper7.NativeGraphWriter
open NativeGraphTable NativeGraphLabels NativeGraphProgram NativeGraphMeasure NativeGraphTrial NativePhysicalSlots.Packing NativePhysicalSlots.File NativePhysicalSlots.Stream NativeMoment NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat BooleanTree PermissionBareRecordRelation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def edgesFile (P:Ports k) (b u pw a vw cw:Term k):Plan k:=
  times (P.dims 0) (edge P.up b.up u.up pw.up a.up vw.up cw.up index)

theorem all_edges (P:Ports k) (b u pw a_ vw cw:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (C U:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool)
    (ready:Ready P v m C a x y) (grid:Powers m (b.eval v) (u.eval v) C) (lim:u.eval v=U) (er:E≤U)
    (vi:vw.eval v=V.size) (ci:cw.eval v=B.size) (av:a_.eval v=a) (pw_:pw.eval v=(packets (graphTag x y a)).size)
    (pp:packets (graphTag x y a)<U) (sp:2^a<U) (two:2≤U) (room:(rawEdges x y Y X).length≤C)
    (data:view m 0 (rawEdges x y Y X).length=rawEdges x y Y X):
    text_ U m C (edgesFile P b u pw a_ vw cw) v=geometry (placement (graphTag x y a)) Y X:=by
  rw [edgesFile,repeat_ _ _ _ _ _ _ (ready.sizes_.1 ▸ er),ready.sizes_.1,geometry,blocks]
  apply List.flatMap_congr;intro j hj;let i:Fin E:=⟨j,List.mem_range.mp hj⟩
  have h:=edge_code P.up b.up u.up pw.up a_.up vw.up cw.up index (extend v j) m C U x y Y X (ready.lifted j)
  simp only [Term.lifted,index_value] at h
  exact h grid lim i rfl vi ci av pw_ pp sp two room data

def portion (P:Ports k) (b u n pw a vw cw:Term k):Plan k:=
  .seq (edgesFile P b u pw a vw cw) (symbolsFile P b u n a)
def namedFile (P:Ports k) (b u n pw a vw cw:Term k):Plan k:=
  NativeGraphFrame.frame (by decide:3≤252) (fun i=>NativeGraphFrame.unary (by decide:3≤252) i (![P.dims 0,a,n] i)) (portion P b u n pw a vw cw)
def target:Plan 9:=namedFile source.up.up u.up.up u.up.up index.up index (Term.var (k:=7) 3).up.up (Term.var (k:=7) 4).up.up (Term.var (k:=7) 5).up.up
def bindLayout:Plan 7:=select_ (numPackets source).test (chooseWidth u.up u.up index target)
noncomputable def layout (x:Fin E→Fin V) (y:Fin E→Fin B) (a:ℕ) (Y X:Fin E→Bool):Input:=
  let tag:=graphTag x y a;RawFamily.binarySource (by decide:3≤252) ![E,a,packets tag] (geometry (placement tag) Y X++NativePhysicalSlots.File.words (labels tag))

theorem layout_bytes (x:Fin E→Fin V) (y:Fin E→Fin B) (Y X:Fin E→Bool) (ws:W a≤E+1) (density:packets (graphTag x y a)≤3*E):
    let v:=widths E V B a;let m:=rows 0 (memory (rawEdges x y Y X)) (whole.rows v)
    text_ (u.eval v) m (end_.eval v) bindLayout v=Fields.bits (layout x y a Y X):=by
  let tag:=graphTag x y a;let v:=widths E V B a;let m:=rows 0 (memory (rawEdges x y Y X)) (whole.rows v)
  let C:=end_.eval v;let U:=u.eval v;let P:=packets tag;let z:=extend v P;let t:=extend z P.size
  obtain ⟨ready,power,keep⟩:=prepared (a:=a) x y Y X
  change Ready source v m C a x y at ready
  change Powers m U U C at power
  have budget:U=sum_ E V B a:=budget_ ..
  have room:3*E<U:=by rw [budget];unfold sum_;have bound:2*E≤E*(V+B+2):=(Nat.mul_comm _ E).trans_le (Nat.mul_le_mul_left E (by omega));omega
  have pp:P<U:=density.trans_lt room
  have we:W a<U:=by rw [budget];unfold sum_;omega
  have sp:2^a<U:=(Nat.pow_le_pow_left (by decide:2≤64) a).trans_lt we
  have size:E≤U ∧ a≤U ∧ 64≤U:=by rw [budget];unfold sum_;omega
  have rz:(rawEdges x y Y X).length≤U:=by
    rw [raw_size,budget];unfold sum_
    have vsize:V.size≤V:=Nat.size_le.mpr Nat.lt_two_pow_self
    have bsize:B.size≤B:=Nat.size_le.mpr Nat.lt_two_pow_self
    exact (Nat.mul_le_mul_left E (by omega:V.size+B.size+2≤V+B+2)).trans (Nat.le_add_left ..)
  have avail:U≤C:=by
    have h:PermissionExposedPublicPowers.site U U 0 0<C:=(power 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
    simpa only [PermissionExposedPublicPowers.site,Cuboid.index,Nat.zero_mul,Nat.add_zero] using h.le
  have source_:view m 0 (rawEdges x y Y X).length=rawEdges x y Y X:=
    (view_congr m (memory (rawEdges x y Y X)) 0 _ (fun j hj=>keep _ (by change _<U;omega))).trans (memory_view _)
  have found:= (counts_ source v m C x y ready).2.2
  let next:=chooseWidth u.up u.up index target
  have one:=selected_ (numPackets source).test next U m C P v pp (fun j _=>found.2 j)
  have two:=choose_width u.up u.up index target z m C (by simpa only [z,Term.lifted] using power)
    (by rw [index_value,Term.lifted];exact pp)
  change text_ U m C bindLayout v=_;apply one.trans;apply two.trans
  let r:=source.up.up;let b:=u.up.up;let ax:=(Term.var (k:=7) 3).up.up;let vl:=(Term.var (k:=7) 4).up.up;let cl:=(Term.var (k:=7) 5).up.up
  have actual:= (ready.lifted P).lifted P.size
  have pow_:Powers m (b.eval t) (b.eval t) C:=by simpa only [b,t,z,Term.lifted] using power
  have bv:b.eval t=U:=by simp only [b,t,z,Term.lifted];rfl
  have edge_:=all_edges r b b index ax vl cl t m C U x y Y X actual pow_ bv size.1
    (by simp only [vl,t,z,Term.lifted];rfl) (by simp only [cl,t,z,Term.lifted];rfl) (by simp only [ax,t,z,Term.lifted];rfl)
    (index_value ..) pp sp (by omega) (rz.trans avail) source_
  have symbols_:=all_symbols r b b index.up ax t m C U x y actual pow_ bv size.2.2 we.le
    (by rw [Term.lifted,index_value]) (by simp only [ax,t,z,Term.lifted];rfl) (by rw [Term.lifted,index_value];exact pp.le) size.2.1
  let dims_:Fin 3→Term 9:=![r.dims 0,ax,index.up]
  have ids:∀j,(dims_ j).eval t=(![E,a,P]:Fin 3→ℕ) j:=by intro j;fin_cases j <;>rfl
  have fees (j:Fin 3):(dims_ j).eval t≤U:=by rw [ids];fin_cases j;exact size.1;exact size.2.1;exact pp.le
  have done_:=NativeGraphFrame.framed (by decide:3≤252) dims_ (portion r b b index.up index ax vl cl) t m C U fees
  change text_ U m C target t=_;apply done_.trans
  change Fields.bits (RawFamily.binarySource _ _ (_++_))=_
  rw [edge_,symbols_]
  exact congrArg (fun xs:Fin 3→ℕ=>Fields.bits (RawFamily.binarySource (by decide) xs _)) (funext ids)

end Paper7.NativeGraphWriter
#print axioms Paper7.NativeGraphWriter.layout_bytes
