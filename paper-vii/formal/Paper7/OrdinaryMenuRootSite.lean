import Paper7.OrdinaryMenuRootScale
import Paper7.OrdinaryMenuLocalDegree
import Paper7.NativeDfsHermiteFrame
import Paper7.NativeDfsRootFrame

/-! The active root is built with the true endpoint of every public
seat and the literal source as its descriptor. Its numerical recovery
header is obtained by the ordinary graph bootstrap, including the
original-vertex directory and the saved source record. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
open SourceSeats SourceFormula SourceFilling SourceHost NativeNetwork NativePackets CNFCloning
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsNetwork.PacketPorts NativePhysicalSlots
open NativePhysicalSlots.File NativeGraphLabels NativeGraphTrial NativeDfsLagrange.Original
open scoped Classical
attribute [local irreducible] Prints Computes PermissionModulusLift.lifted
structure RootJob(δ:ℕ) where
  l:Layout
  small:∀j,Fintype.card (Fiber l.p.F j)≤δ
  big:minimum δ≤lam l.p
namespace RootJob
variable {δ:ℕ}
def raw (j:RootJob δ):=j.l.src
def x(q:RootJob δ)(i:Fin q.l.M):Fin q.l.variables_:=leftID ⟨q.l,i⟩
def y(q:RootJob δ)(i:Fin q.l.M):Fin q.l.clauses_:=rightID ⟨q.l,i⟩
def ord(q:RootJob δ):Fin q.l.M≃q.l.graph.E:=q.l.places_.name.trans
  (MarkedSeats.wire (halves (h:=q.l.h) q.l.pos) q.l.baseGraph_ (base (sideOwner q.l.p.F) (rows q.l.p) (cols q.l.p) q.l.room (places q.l.p)))
theorem cut(q:RootJob δ):SourceSchedule.cutoff δ≤lam q.l.p:=(Nat.le_max_left _ _).trans q.big
theorem lx(q:RootJob δ)(three:3≤δ)(v:Fin q.l.variables_):Fintype.card {e//q.x e=v}≤δ:=by
  let ee:{e//q.x e=v}≃Left q.l ((variableOrder q.l).name v):=
    q.ord.subtypeEquiv (fun _=>(variableOrder q.l).name.symm.apply_eq_iff_eq_symm_apply)
  exact (Fintype.card_congr ee).trans_le (left_degree q.l δ three q.small _)
theorem ry(q:RootJob δ)(v:Fin q.l.clauses_):Fintype.card {e//q.y e=v}=2:=by
  let ee:{e//q.y e=v}≃Right q.l ((clauseOrder q.l).name v):=
    q.ord.subtypeEquiv (fun _=>(clauseOrder q.l).name.symm.apply_eq_iff_eq_symm_apply)
  exact (Fintype.card_congr ee).trans (right_degree ..)
def graph(q:RootJob δ):OriginalGraph where
  E:=q.l.M
  V:=q.l.variables_
  H:=q.l.clauses_
  x:=q.x
  y:=q.y
  Y:=fun _=>false
  X:=fun _=>false
  s:=q.l.scale
  delta:=1
  p:=q.l.p.n+1
  ell:=1
  descriptor:=q.l.src
def rootSite(q:RootJob δ)(three:3≤δ):ActiveSite where
  scale:=q.l.scale
  delta:=1
  depth:=0
  pos:=by decide
  large:=by simpa only [Nat.div_one] using (active_widths q.l δ q.cut).1
  E:=q.l.M
  V:=q.l.variables_
  H:=q.l.clauses_
  x:=q.x
  y:=q.y
  Y:=fun _=>false
  X:=fun _=>false
  active:=by simpa only [Nat.div_one] using (active_widths q.l δ q.cut).2.1
  left:=fun v=>(q.lx three v).trans (degree_bound q.l δ q.big)
  right:=fun v=>(q.ry v).trans_le ((show 2≤δ by omega).trans (degree_bound q.l δ q.big))
def parent(q:RootJob δ)(three:3≤δ):Parent:=⟨q.rootSite three,q.graph.p,1,q.graph.V+q.graph.H,q.graph.E,fun i=>(0,i),q.graph.archive⟩
theorem exponent(q:RootJob δ)(three:3≤δ):(q.rootSite three).a=q.l.a:=by
  change NativePrinted.exponent (q.l.scale/1).log2 0=2*(lam q.l.p/131072)
  rw [Nat.div_one,scale_];simp [NativePrinted.exponent,NativePrinted.levels]
theorem depth_(q:RootJob δ)(three:3≤δ):(q.parent three).u=lam q.l.p/131072:=by
  change NativePrinted.levels (q.l.scale/1).log2 0=lam q.l.p/131072
  rw [Nat.div_one,scale_];simp [NativePrinted.levels]
def live(q:RootJob δ)(three:3≤δ):Recovery.Live:=
  ⟨q.parent three,Nat.zero_lt_succ _,by rw [depth_];have h:=q.l.pos;change 0<2*(lam q.l.p/131072) at h;omega⟩

theorem graph_file:Prints (raw (δ:=δ)) (OriginalGraph.source∘graph):=by
  let s:=raw (δ:=δ);let f:=l (δ:=δ)
  have amounts(i:Fin 7):Num s (fun q=>q.graph.fields i):=by
    fin_cases i
    · exact cells.reindex f
    · exact vertices.reindex f
    · exact clauses.reindex f
    · exact measure.reindex f
    · exact constant s (tally 1)
    · exact ((n_.reindex Layout.p).reindex f).successor
    · exact constant s (tally 1)
  let E:=fun q:RootJob δ=>q.l.M
  let I:=At E;let S:=indexed s E
  let e:=fun p:I=>(⟨p.1.l,p.2⟩:Site)
  let L:=left_file.reindex e;let R:=right_file.reindex e
  let left:=binaryId S (fun p:I=>p.1.l.variables_.size) (fun p=>(p.1.x p.2).val)
    ((copy S).first.then_ ((width_ (vertices.reindex f)).reindex Sigma.fst)) L
    (fun p=>(p.1.x p.2).isLt.trans_le (Nat.lt_size_self _).le)
  let right:=binaryId S (fun p:I=>p.1.l.clauses_.size) (fun p=>(p.1.y p.2).val)
    ((copy S).first.then_ ((width_ (clauses.reindex f)).reindex Sigma.fst)) R
    (fun p=>(p.1.y p.2).isLt.trans_le (Nat.lt_size_self _).le)
  have each_:Prints S (fun p:I=>edgeRow (endpoints p.1.x p.1.y) (fun _=>false) (fun _=>false) p.2.val):=by
    apply (left.append (right.append (constant S [false,false]))).congr;intro p
    have inside:p.2.val<p.1.l.M:=p.2.isLt
    simp only [edgeRow,edgeIndex,bitAt,Bool.false_eq_true,if_false,if_true,endpoints,dif_pos inside]
    rfl
  have geo:Prints s (fun p=>p.graph.graph.raw):=by
    apply (ChoiceGrid.collect s E (fun p i=>edgeRow (endpoints p.x p.y) (fun _=>false) (fun _=>false) i.val)
      (cells.reindex f) each_).congr
    intro p;change _=(List.range _).flatMap _;rw [←List.map_coe_finRange,List.flatMap_map];rfl
  exact (tuple_written s _ amounts).both (geo.both (copy s))
theorem parent_file (three:3≤δ):Prints (raw (δ:=δ)) (fun q=>(q.parent three).file):=
  (graph_file.then_ (OriginalGraph.boot.reindex graph)).second
end RootJob
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.rootSite
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.RootJob.parent_file
