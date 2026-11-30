import Paper7.OrdinaryMenuGenuineTarget

/-! The two incident-port lists are produced from the original CNF and one
vertex ordinal. Each entry is the actual physical seat in the native
packing, with the offset appropriate to the X or Y assignment bank. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History OrdinaryMenuProbe NativePhysicalSlots
open scoped Classical
attribute [local irreducible] Prints Computes
abbrev Sites(b:Bool):=Target.Places Native.q b
abbrev s (b:Bool):=Target.rawSites Native.src Native.q b
def m {b:Bool}(v:Sites b):ℕ:=v.1.q.m
def active_ (b:Bool):(v:Sites b)→Fin (m v)→Bool:=by
  cases b with
  |true=>exact fun v=>v.1.q.leftMask v.2
  |false=>exact fun v=>v.1.q.rightMask v.2
def endpoint (b:Bool)(n:Native)(i:Fin n.q.m):ℕ:=if b then
  (n.q.lefts.symm (n.q.N.left (n.q.edges i))).val else
  (n.q.rights.symm (n.q.N.right (n.q.edges i))).val
theorem index_eq {A B:Type} {k:ℕ} (e:Fin k≃A)(f:B→A)(v:Fin k)(i:B):
    f i=e v ↔ (e.symm (f i)).val=v.val:=by
  constructor
  · intro h;rw [h,Equiv.symm_apply_apply]
  · intro h;apply e.symm.injective;rw [Equiv.symm_apply_apply];exact Fin.ext h
theorem test_at(b:Bool)(v:Sites b)(i:Fin (m v)):
    active_ b v i=decide (endpoint b v.1 i=v.2.val):=by
  cases b with
  |true=>exact decide_eq_decide.mpr (index_eq _ _ _ _)
  |false=>exact decide_eq_decide.mpr (index_eq _ _ _ _)
theorem size_(b:Bool):Num (s b) m:=(copy (s b)).first.then_ (Native.widths.2.2.reindex Sigma.fst)
abbrev Samples(b:Bool):=At (m (b:=b))
def sample(b:Bool):=indexed (s b) m
def edgeOf {b:Bool}(p:Samples b):Native.Edge:=⟨p.1.1,p.2⟩
theorem edge_source (b:Bool):Prints (sample b) (Native.edgeSrc∘edgeOf):=
  (copy (sample b)).first.first.both (copy (sample b)).second
theorem bit_(b:Bool):Flag (sample b) (fun z:Samples b=>active_ b z.1 z.2):=by
  let f:=copy (sample b)
  have pos:= (edge_source b).then_ ((Native.incidence b).reindex (edgeOf (b:=b)))
  exact (Capped.totalize (equals pos.computes f.first.second.computes)).congr
    (fun p=>congrArg (fun v:Bool=>[v]) (test_at b p.1 p.2).symm)
theorem mask (b:Bool):Prints (s b) (fun v=>List.ofFn (active_ b v)):=
  vector (s b) m (active_ b) (size_ b) (bit_ b)
def count {b:Bool}(v:Sites b):ℕ:=(slots (active_ b v)).length
theorem counted(b:Bool):Num (s b) count:=MaskFiles.cardinal (active_ b) (size_ b) (mask b)
abbrev Local(b:Bool):=At (count (b:=b))
def localSource(b:Bool):=indexed (s b) count
def at_ {b:Bool}(v:Local b):=NativePhysicalSlots.physical (active_ b v.1) v.2
theorem slot(b:Bool):Num (localSource b) (fun v=>(at_ v).val):=by
  let f:=copy (localSource b)
  exact MaskFiles.locate (fun v:Local b=>active_ b v.1) (f.first.then_ ((size_ b).reindex Sigma.fst))
    (f.first.then_ ((mask b).reindex Sigma.fst)) Sigma.snd f.second
theorem ports(b:Bool):Num (s b) (fun v=>(Target.site Native.q b v).k):=by
  cases b with
  |true=>exact counted true
  |false=>exact counted false
theorem names(b:Bool):Num (Vertex.portSrc (s b) (Target.site Native.q b))
    (fun v:Vertex.Port (Target.site Native.q b)=>((Target.site Native.q b v.1).ids v.2).val):=by
  cases b with
  |false=>exact slot false
  |true=>
    let z:=copy (localSource true)
    exact Capped.totalize (plus (z.first.then_ ((size_ true).reindex Sigma.fst)).computes (slot true).computes)
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.mask
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Scopes.names
