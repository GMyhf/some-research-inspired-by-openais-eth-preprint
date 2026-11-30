import Paper7.OrdinaryMenuProbeVertex
import Paper7.OrdinaryMenuProbeAffine
import Paper7.NativePhysicalSlots
import Paper7.NativeValueProbeDirectLaw

/-! The circuit for one guessed X,Y term is obtained from a specified
packing. The source describes the real incident port order, the two local
truth tables, all packet column slots and their original wire names.
These records can vary freely between inputs. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf.RingFiles
open NativeDfsLagrange.Original NativeNetwork NativePackets NativeValueOracle NativePhysicalSlots PermissionModulusSchedule
open scoped BigOperators Classical
structure Target where
  field:Probe.Data
  N:Net (Integral field.s field.ell)
  m:ℕ
  v:ℕ
  c:ℕ
  edges:Fin m≃N.E
  lefts:Fin v≃N.V
  rights:Fin c≃N.W
  a:ℕ
  B:ℕ
  F:Packing N a B
  t:FinitePrecision.Word (a+1)
namespace Target
abbrev s (q:Target):=q.field.s
abbrev w (q:Target):=q.field.w
abbrev ell (q:Target):=q.field.ell
def bits (q:Target):=q.m+q.m
abbrev π (q:Target):=Placed.reduceAt q.field.f q.w q.ell
def point (q:Target):Integral q.s q.ell:=NativeDfsProbe.Integral.liftPoint q.field.f q.ell (degree q.s) q.field.i
theorem reduction (q:Target):q.π q.point=q.field.node:=by
  change Placed.reduceAt q.field.f q.w q.ell (NativeDfsProbe.Integral.liftPoint q.field.f q.ell (degree q.s) q.field.i)=
    NativeDfsProbe.node q.field.f (n0 q.s+1) q.w q.ell q.field.i
  rw [←dim];exact Placed.probe_value q.field.f _ _ _ _ q.field.fits
def X (q:Target) (d:Fin q.bits→Bool) (e:q.N.E):=d ((q.edges.symm e).castAdd q.m)
def Y (q:Target) (d:Fin q.bits→Bool) (e:q.N.E):=d (Fin.natAdd q.m (q.edges.symm e))
def local_ (q:Target) (hit:Fin q.m→Bool) (side:Fin q.m→Fin q.bits)
    (table:(q.N.E→Bool)→Integral q.s q.ell):Vertex where
  s:=q.s
  w:=q.w
  ell:=q.ell
  n:=q.bits
  k:=(slots hit).length
  ids:=fun j=>side (physical hit j)
  table x:=q.π (table (fun e=>let j:=q.edges.symm e;if h:hit j then x (ordinal hit j h) else false))
theorem local_eval (q:Target) (hit:Fin q.m→Bool) (side:Fin q.m→Fin q.bits)
    (T:(q.N.E→Bool)→Integral q.s q.ell)
    (loc:∀x y:(q.N.E→Bool),(∀e,hit (q.edges.symm e)=true→x e=y e)→T x=T y) (d:Fin q.bits→Bool):
    let V:=q.local_ hit side T
    V.table (d∘V.ids)=q.π (T (fun e=>d (side (q.edges.symm e)))):=by
  apply congrArg q.π;apply loc;intro e h
  simp only [Function.comp_apply,dif_pos h]
  change d (side (physical hit (ordinal hit (q.edges.symm e) h)))=d (side (q.edges.symm e))
  rw [occupied_ordinal]
def leftMask (q:Target) (v:Fin q.v) (i:Fin q.m):Bool:=decide (q.N.left (q.edges i)=q.lefts v)
def rightMask (q:Target) (v:Fin q.c) (i:Fin q.m):Bool:=decide (q.N.right (q.edges i)=q.rights v)
def left (q:Target) (v:Fin q.v):Vertex:=q.local_ (q.leftMask v) (Fin.natAdd q.m) (q.N.lval (q.lefts v))
def right (q:Target) (v:Fin q.c):Vertex:=q.local_ (q.rightMask v) (fun i=>i.castAdd q.m) (q.N.rval (q.rights v))
theorem left_eval (q:Target) (v:Fin q.v) (d:Fin q.bits→Bool):
    (q.left v).table (d∘(q.left v).ids)=q.π (q.N.lval (q.lefts v) (q.Y d)):=by
  apply local_eval;intro x y k;apply q.N.llocal (q.lefts v) x y;intro e h
  apply k e;simp only [leftMask,Equiv.apply_symm_apply,h,decide_true]
theorem right_eval (q:Target) (v:Fin q.c) (d:Fin q.bits→Bool):
    (q.right v).table (d∘(q.right v).ids)=q.π (q.N.rval (q.rights v) (q.X d)):=by
  apply local_eval;intro x y k;apply q.N.rlocal (q.rights v) x y;intro e h
  apply k e;simp only [rightMask,Equiv.apply_symm_apply,h,decide_true]
def edge (q:Target) (e:Fin q.m):Affine:=
  let r:=q.F.rowWire.symm (q.edges e)
  ⟨q.field,q.a,q.B,q.F.P,q.t,r.1,r.2,q.bits,
    fun j=>(q.edges.symm (q.F.colWire ⟨r.1,j⟩)).castAdd q.m,Fin.natAdd q.m e⟩
def form_ (q:Target) (d:Fin q.bits→Bool) (e:q.N.E):Integral q.s q.ell:=
  ProbeDirect.edgeForm q.F (weights q.F.P q.t q.point) (q.X d) e
def affine (q:Target) (d:Fin q.bits→Bool) (e:q.N.E):=if q.Y d e then q.form_ d e else 1-q.form_ d e
theorem edge_eval (q:Target) (i:Fin q.m) (d:Fin q.bits→Bool):
    Affine.Draw.result ⟨q.edge i,d⟩=q.π (q.affine d (q.edges i)):=by
  let pos:=q.F.rowWire.symm (q.edges i)
  have val_:=ProbeRow.map_row q.π (algebraMap TruncatedProbeMenu.Base (Integral q.s q.ell))
    q.F.P q.t q.point pos.1 ((colEquiv q.F (q.X d)) pos.1) pos.2
  rw [q.reduction] at val_
  have y:q.Y d (q.edges i)=d (Fin.natAdd q.m i):=by simp [Y]
  change (if d (Fin.natAdd q.m i) then _ else 1-_) = q.π (if q.Y d (q.edges i) then _ else 1-_)
  rw [y];cases h:d (Fin.natAdd q.m i) <;>simp only [Bool.false_eq_true,if_false,if_true,map_sub,map_one]
  · exact congrArg (1-·) val_.symm
  · exact val_.symm
end Target
end Paper7.OrdinaryMenuProbe
#print axioms Paper7.OrdinaryMenuProbe.Target.left_eval
#print axioms Paper7.OrdinaryMenuProbe.Target.edge_eval
