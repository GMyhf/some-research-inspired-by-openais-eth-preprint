import Paper7.NormalBarrierBinaryPathSource
import Paper7.NormalBarrierBinaryPathBounds
import Paper7.NativeDfsReindex

/-! The semantic network is renumbered to the two contiguous vertex
sets and compact edge numbers of the historical binary root input.
Every original or added wire has a separate equality column. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Geometry
open NativeDfsActive NativeDfsNetwork NativeNetwork LiteralBasis BitPath StatePath
open scoped Classical

def sumIds {A B:Type} {a b:ℕ} (f:A≃Fin a) (g:B≃Fin b):A⊕B≃Fin (a+b):=
  (f.sumCongr g).trans finSumFinEquiv
def pairs {A B:Type} {a b:ℕ} (f:A≃Fin a) (g:B≃Fin b):A×B≃Fin (a*b):=
  (f.prodCongr g).trans finProdFinEquiv
def bools:Bool≃Fin 2 where
  toFun b:=if b then 1 else 0
  invFun i:=decide (i=1)
  left_inv b:=by cases b <;>decide
  right_inv i:=by fin_cases i <;>decide
abbrev Width (a:ExtensionNetwork.Source):=bundleBits a.width
abbrev Blocks (a:ExtensionNetwork.Source):=groups a.width (Width a)
abbrev Links (a:ExtensionNetwork.Source):=a.graph.E+(a.width+(a.width+((Blocks a+1)*Width a)))
abbrev Vertices (a:ExtensionNetwork.Source):=(a.graph.V+a.graph.H)+(a.width+(Blocks a+2))
abbrev Wire (a:ExtensionNetwork.Source):=Edge (Fin a.graph.E) a.width (Blocks a) (Width a)
abbrev Vertex (a:ExtensionNetwork.Source):=BitPath.Site (ExtensionNetwork.Site a.graph) a.width (Blocks a)
def wire (a:ExtensionNetwork.Source):Wire a≃Fin (Links a):=
  sumIds (Equiv.refl _) (sumIds (Equiv.refl _) (sumIds (Equiv.refl _) (pairs (Equiv.refl _) (Equiv.refl _))))
def vertex (a:ExtensionNetwork.Source):Vertex a≃Fin (Vertices a):=
  sumIds (Equiv.refl _) (sumIds (Equiv.refl _) (sumIds (Equiv.refl _) bools))
def half (a:ExtensionNetwork.Source):Wire a×Bool≃Fin (Links a*2):=pairs (wire a) bools
structure Job where
  a:ExtensionNetwork.Source
  q:OriginalOutlets a
  separate:Function.Injective q.wire
  seed:BinaryPath.Seed a.width

def Job.left (p:Job) (i:Fin (Links p.a*2)):Fin (Vertices p.a):=
  let u:=(half p.a).symm i
  vertex p.a (BitPath.endpoint p.q.host u.1 u.2)
def Job.right (p:Job) (i:Fin (Links p.a*2)):Fin (Links p.a):=wire p.a ((half p.a).symm i).1
def Job.net (p:Job):Net Bit:=
  reindex (subdivided (graph p.q.host p.seed)) (half p.a) (vertex p.a) (wire p.a)
theorem Job.left_set (p:Job):p.net.left=p.left:=rfl
theorem Job.right_set (p:Job):p.net.right=p.right:=rfl
def Job.original (p:Job) (descriptor:NativeDfsControl.Files.Word):OriginalGraph where
  E:=Links p.a*2
  V:=Vertices p.a
  H:=Links p.a
  x:=p.left
  y:=p.right
  Y:=fun _=>false
  X:=fun _=>false
  s:=max 3 (Links p.a*2)
  delta:=max p.a.graph.delta (3*Width p.a)
  p:=1
  ell:=1
  descriptor:=descriptor
theorem Job.root (p:Job):contraction p.net=dual (B p.a.width) p.seed.2 (OwnedLocals.contract p.a.model p.seed.1):=
  (reindexed ..).trans (original_subdivision p.q p.separate p.seed)
theorem Job.size (p:Job):Links p.a*2≤22*(p.a.graph.E+p.a.width+1):=by
  have eq_:Fintype.card (Wire p.a)=Links p.a:=by simp [Wire,Edge,Links]
  have a_:=linear_edges (E:=Fin p.a.graph.E) (w:=p.a.width)
  rw [eq_,Fintype.card_fin] at a_;omega
theorem left_degree (p:Job) (D:ℕ) (old:∀v,(BitPath.ports p.q.host.endpt v).card≤D) (v:Fin (Vertices p.a)):
    (Finset.univ.filter (fun i:Fin (Links p.a*2)=>p.left i=v)).card≤6*max D (Nat.clog 2 (Nat.clog 2 (p.a.width+4))):=by
  letI : DecidableEq (Vertex p.a):=Classical.decEq _
  let v':=(vertex p.a).symm v
  have eq_: (Finset.univ.filter (fun i:Fin (Links p.a*2)=>p.left i=v)).card=
      (BitPath.ports (BitPath.endpoint (b:=Width p.a) p.q.host) v').card:=by
    apply Finset.card_bij (fun i _=>(half p.a).symm i)
    · intro i hi;simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hi
      apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
      exact (vertex p.a).injective (by rw [Equiv.apply_symm_apply];exact hi)
    · intro i _ j _ eq;exact (half p.a).symm.injective eq
    · intro e he;refine ⟨half p.a e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,(half p.a).symm_apply_apply e⟩
      have h:BitPath.endpoint p.q.host e.1 e.2=v':=(Finset.mem_filter.mp he).2
      simp [Job.left,h,v']
  rw [eq_];exact ports_ p.q.host p.separate D old v'
theorem right_degree (p:Job) (j:Fin (Links p.a)):
    (Finset.univ.filter (fun i:Fin (Links p.a*2)=>p.right i=j)).card=2:=by
  let f:({i:Fin (Links p.a*2)//p.right i=j})≃Bool:=
    {toFun:=fun i=>((half p.a).symm i.val).2
     invFun:=fun b=>⟨half p.a ((wire p.a).symm j,b),by simp [Job.right]⟩
     left_inv:=by intro i;apply Subtype.ext;apply (half p.a).symm.injective;rw [Equiv.symm_apply_apply]
                  apply Prod.ext
                  · apply (wire p.a).injective;rw [Equiv.apply_symm_apply];exact i.property.symm
                  · rfl
     right_inv:=by intro b;simp}
  simpa only [Fintype.card_subtype,Fintype.card_bool] using Fintype.card_congr f
end Paper7.NormalBarrier.BinaryPath.Geometry
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.Job.root
#print axioms Paper7.NormalBarrier.BinaryPath.Geometry.right_degree
