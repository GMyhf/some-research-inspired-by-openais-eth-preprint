import Paper7.MainUniformTupleWords

/-! A complete legal global tuple is selected by its mixed-radix rank. From
one physical input the same ordinary subroutine derives every group target,
including every copy of every excluded character, and both local scan files. -/
noncomputable section
namespace Paper7.MainUniform.TupleScan
open NativeDfsControl NativeDfsControl.Files Numbers Labels Scope ScanEntries ScanLayout TupleWords
open ScanTests MeasurementVector WorkTape MainMeasurements MainGroups

structure Base where
  c : Scope.Bounded
  lo : ℕ
  k : ℕ
  t : Fin c.Q
  E : Finset (Fin c.V)
namespace Base
def dims (p:Base):Fin 3→ℕ:=![p.lo,p.k,p.t.val]
def mask (p:Base):Word:=List.ofFn (fun v=>decide (v∈p.E))
def input (p:Base):Word:=pair p.c.raw (pair (tuple p.dims) p.mask)
def cols (p:Base):ℕ:=p.c.copies*(badIDs p.c p.lo p.k).card
def m (p:Base):Grid:=⟨p.c.Size,p.c.r,p.cols,p.c.size_pos⟩
def limit (p:Base):ℕ:=2*p.c.V/p.c.r
def z (p:Base):ℕ:=p.m.e+p.limit
def cap (p:Base):ℕ:=2^p.z
def padded (p:Base):Word:=pair (tally p.cap) p.input
def bill (p:Base):ℕ:=p.input.length+p.cap

theorem group_bound (p:Base) (g:Fin p.c.r):(members p.c p.t g).card≤p.limit:=
  (Nat.le_div_iff_mul_le p.c.groups).mpr (by
    have bounded:=(dimensions p.c p.lo p.k p.t).2.1 g;simpa only [layout,Nat.mul_comm _ p.c.r] using bounded)
theorem price (p:Base):p.cap≤p.m.count^2*2^p.limit:=by
  rw [cap,z,pow_add];exact Nat.mul_le_mul_right _ p.m.bounds.2

theorem raw:Computes input (fun p=>p.c.raw):=(copy input).computes.first
theorem param (i:Fin 3):N input (fun p=>p.dims i):=(copy input).computes.second.first.then_ (tuple_field _ i).computes
theorem width_:N input (fun p=>p.c.Size):=Walk.size_ input (fun p=>p.c.input) raw
theorem groups:N input (fun p=>p.c.r):=Input.arg input (fun p=>p.c.input) raw 4
theorem col_:N input cols:=mul (copies input Base.c raw) (height input Base.c raw Base.lo Base.k (param 0) (param 1))
theorem mesh:Computes input (Grid.file∘m):=width_.both (groups.both (col_.both (constant input []).computes))
theorem lim:N input limit:=quot (mul (const input 2) (Input.arg input (fun p=>p.c.input) raw 0)) groups (fun p=>p.c.groups)
theorem exp_:N input z:=plus (mesh.then_ (Grid.exponent.reindex m)) lim
theorem prepared:Priced bill input padded:=preserve (exponential input z exp_) (fun _=>Nat.le_add_right ..)

theorem smaller:Computes padded (Grid.padded∘m):=by
  have s:Computes padded input:=(copy padded).computes.second
  have n:=s.then_ (mesh.then_ (Grid.exponent.reindex m))
  have g (p:Base):2^p.m.e≤p.cap:=Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have power_:=Grid.power padded (fun _=>2) (Grid.e∘m) cap (fun _=>(by decide:0<2)) g (const padded 2) n (copy padded).computes.first
  exact power_.both (s.then_ mesh)

def total (p:Base):ℕ:=p.m.count
theorem volume:N padded total:=smaller.then_ (Grid.count_.reindex m)
end Base

structure Query where
  p : Base
  i : Fin p.total
namespace Query
def source (q:Query):Word:=pair q.p.padded (tally q.i.val)
def tag (q:Query):q.p.m.Tag:=q.p.m.word q.i
def group (q:Query) (g:Fin q.p.c.r):ScanTests.Group:=⟨q.p.c,q.p.lo,q.p.k,q.p.t,g,q.p.E,encodeVector q.p.c.Size q.p.cols (q.tag g)⟩
abbrev At:=Σq:Query,Fin q.p.c.r
def src (a:At):Word:=pair a.1.source (tally a.2.val)
def req (a:At):Grid.Slice:=⟨a.1.p.m,a.1.i,a.2⟩
def G (a:At):ScanTests.Group:=a.1.group a.2
theorem pfile:Computes src (fun a=>a.1.p.padded):=(copy src).computes.first.first
theorem old:Computes src (fun a=>a.1.p.input):=pfile.second
theorem id_:N src (fun a=>a.2.val):=(copy src).computes.second
theorem sliceFile:Computes src (Grid.Slice.raw∘req):=
  (pfile.then_ (Base.smaller.reindex (fun a:At=>a.1.p))).both ((copy src).computes.first.second.both id_)
theorem group_raw:Computes src (ScanTests.Group.input∘G):=by
  let p:=fun a:At=>a.1.p
  have field_ (i:Fin 3):N src (fun a=>(p a).dims i):=old.then_ ((Base.param i).reindex p)
  have dims_:Computes src (fun a=>tuple (G a).dims):=(field_ 0).both ((field_ 1).both ((field_ 2).both (id_.both (constant src []).computes)))
  have target:=sliceFile.then_ (Grid.Slice.computed.reindex req)
  exact old.first.both (dims_.both (old.second.second.both target))
theorem group_padded:Computes src (ScanTests.Group.padded∘G):=by
  let p:=fun a:At=>a.1.p
  have cap_:N src (fun a=>(p a).cap):=pfile.first
  have high:=group_raw.then_ (ScanTests.Group.height.reindex G)
  have fits (a:At):2^(G a).h≤(p a).cap:=Nat.pow_le_pow_right (by decide)
    (((p a).group_bound a.2).trans (Nat.le_add_left ..))
  have pad:=Grid.power src (fun _=>2) (ScanTests.Group.h∘G) (fun a=>(p a).cap) (fun _=>(by decide:0<2)) fits (const src 2) high cap_
  exact pad.both group_raw

theorem result:Computes src (ScanTests.Group.answer∘G):=group_padded.then_ (ScanTests.Group.from_work.reindex G)
theorem first:N src (fun a=>FilterRank.firstCode (G a).hit):=result.first

def ready (q:Query):Bool:=decide (∀g:Fin q.p.c.r,0<FilterRank.firstCode (q.group g).hit)
theorem ready_:Computes source (fun q=>[q.ready]):=by
  have fields:=lt_ (const src 0) first
  have groups:N source (fun q=>q.p.c.r):=(copy source).computes.first.second.then_ (Base.groups.reindex Query.p)
  apply (ScanTests.every source (fun q=>q.p.c.r) (fun q g=>decide (0<FilterRank.firstCode (q.group g).hit)) groups fields).congr
  intro q;simp only [ready,decide_eq_true_eq]
end Query
end Paper7.MainUniform.TupleScan
#print axioms Paper7.MainUniform.TupleScan.Base.prepared
#print axioms Paper7.MainUniform.TupleScan.Base.price
#print axioms Paper7.MainUniform.TupleScan.Query.result
#print axioms Paper7.MainUniform.TupleScan.Query.ready_
