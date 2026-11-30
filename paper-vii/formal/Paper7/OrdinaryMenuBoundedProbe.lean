import Paper7.OrdinaryMenuVertexWords
import Paper7.OrdinaryMenuLocalDegree
import Paper7.OrdinaryMenuNativeRows

/-! A single ordinary counting function now takes the compact real CNF
and its mode/node, computes the packing and the native probe row records,
and returns the prescribed coefficient digit of the actual completed value. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativeDfsActive NativeDfsActive.History NativeDfsLagrange.Original NativeDfsLeaf NativeDfsLeaf.RingFiles
open OrdinaryMenuProbe CNFCloning CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
structure Bounded(δ:ℕ) where
  native:Native
  occurrences:∀x,Fintype.card (Fiber native.l.p.F x)≤δ
namespace Bounded
variable {δ:ℕ}
abbrev target (p:Bounded δ):=p.native.q
def raw (p:Bounded δ):=src p.native
abbrev Sites b:=Target.Places (target (δ:=δ)) b
def forget(b:Bool)(u:Sites (δ:=δ) b):Scopes.Sites b:=⟨u.1.native,u.2⟩
private theorem row_reindex {X Y:Type} (s:X→Files.Word) (v:X→OrdinaryMenuProbe.Vertex) (f:Y→X) (δ:ℕ)
    (limited:∀y,(v (f y)).k≤δ) (counts:Num s (fun x=>(v x).k))
    (names:Num (Vertex.portSrc s v) (fun p:Vertex.Port v=>((v p.1).ids p.2).val))
    (cells:Prints (Vertex.spinSrc s) (fun p=>(v p.1).value p.2)):
    Prints (s∘f) (fun y=>(v (f y)).spec):=
  Vertex.record_from (s∘f) (v∘f) δ limited (counts.reindex f)
    (names.reindex (fun p:Vertex.Port (v∘f)=>(⟨f p.1,p.2⟩:Vertex.Port v)))
    (cells.reindex (fun p:Y×Files.Word=>(f p.1,p.2)))

private theorem physical_site (b:Bool) (u:Sites (δ:=δ) b):
    Target.site Native.q b (forget b u)=Target.site target b u:=by cases b <;> rfl

private theorem limited (three:3≤δ) (b:Bool) (p:Sites (δ:=δ) b):
    (Target.site Native.q b (forget b p)).k≤δ:=by
  cases b with
  |false=>exact (Scopes.right_count (forget false p)).trans_le (by omega)
  |true=>exact (Scopes.left_count (forget true p)).trans_le (left_degree _ δ three p.1.occurrences _)

attribute [local irreducible] Paper7.OrdinaryMenuPublic.target in
theorem records (three:3≤δ)(b:Bool):Prints (Target.rawSites raw (target (δ:=δ)) b) (fun v=>(Target.site target b v).spec):=by
  have out:=row_reindex (Scopes.s b) (Target.site Native.q b) (forget (δ:=δ) b) δ (limited three b)
    (Scopes.ports b) (Scopes.names b) (Scopes.output b)
  exact out.congr (fun u=>congrArg Vertex.spec (physical_site b u))

private theorem dimensions_of (x:Bounded δ):
    tuple ![x.native.d.s,x.native.d.w,x.native.d.ell]=tuple ![x.target.s,x.target.w,x.target.ell]:=rfl

attribute [local irreducible] Paper7.OrdinaryMenuPublic.target in
theorem prepared (three:3≤δ):Prints (raw (δ:=δ)) (Target.source∘target):=by
  let f:=native (δ:=δ)
  let e:=fun z:At (fun p:Bounded δ=>p.native.q.m)=>(⟨z.1.native,z.2⟩:Native.Edge)
  exact Target.physical_record raw target (widths.1.reindex f) (widths.2.1.reindex f) (widths.2.2.reindex f)
    (header_.reindex f) ((dimensions.reindex f).congr dimensions_of) (records three) (Native.records.reindex e)
end Bounded
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded.records
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded.prepared
