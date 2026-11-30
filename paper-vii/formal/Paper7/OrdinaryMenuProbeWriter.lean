import Paper7.OrdinaryMenuProbeWitness
import Paper7.OrdinaryMenuFilterFiles
import Paper7.GlobalLayoutCatalogWriter

/-! Construct the actual records of a probe, including the local tables
and the true ordered lists of wire addresses. The source may be an ordinary
CNF or any other representation with these physical local entry programs. -/
noncomputable section
namespace Paper7.OrdinaryMenuProbe
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open GlobalLayout.CatalogWriter GlobalLayout.Catalog CircuitEncoding.Code NativeDfsLeaf NativePublicNumbers NativePhysicalSlots
open scoped Classical
attribute [local irreducible] Prints Computes
namespace Vertex
variable {X:Type} (s:X→Files.Word)(v:X→Vertex)
abbrev Port:=At (fun x=>(v x).k)
abbrev Call:=X×Files.Word
def portSrc:=WordClass.Physical.indexed s (fun x=>(v x).k)
def spinSrc(q:Call (X:=X)):=pair (s q.1) q.2
theorem directory_from (δ:ℕ)(bounded:∀x,(v x).k≤δ)(k_:Num s (fun x=>(v x).k))
    (cell:Prints (spinSrc s) (fun q=>(v q.1).value q.2)):Prints s (fun x=>(v x).directory):=by
  let c:=fun x=>(v x).k;let slots:=fun x=>2^c x
  let I:=At slots;let S:=WordClass.Physical.indexed s slots
  let which(z:I):X×Files.Word:=(z.1,field (c z.1) z.2.val)
  have powers:=power_from s c (fun _=>2^δ)
    (fun x=>Nat.pow_le_pow_right (show 0<2 by decide) (bounded x)) k_ (constant s (tally (2^δ)))
  have bits:=binaryId S (fun q:I=>c q.1) (fun q:I=>q.2.val)
    ((copy S).first.then_ (k_.reindex Sigma.fst)) (copy S).second (fun q=>q.2.isLt)
  exact frames (fun (x:X) (i:Fin (slots x))=>(v x).value (field (c x) i.val)) powers
    (((copy S).first.both bits).then_ (cell.reindex which))
theorem names_from (k_:Num s (fun x=>(v x).k))
    (ptr:Num (portSrc s v) (fun q:Port v=>((v q.1).ids q.2).val)):
    Prints s (fun x=>(v x).names):=frames (fun (x:X) (i:Fin (v x).k)=>tally ((v x).ids i).val) k_ ptr
theorem record_from (δ:ℕ)(bounded:∀x,(v x).k≤δ)(k_:Num s (fun x=>(v x).k))
    (ptr:Num (portSrc s v) (fun q:Port v=>((v q.1).ids q.2).val))
    (cell:Prints (spinSrc s) (fun q=>(v q.1).value q.2)):Prints s (fun x=>(v x).spec):=
  (directory_from s v δ bounded k_ cell).both (names_from s v k_ ptr)
end Vertex
namespace Target
variable {X:Type} (s:X→Files.Word) (q:X→Target)
abbrev Places (left:Bool):=At (fun x=>if left then (q x).v else (q x).c)
def rawSites (left:Bool):=WordClass.Physical.indexed s (fun x=>if left then (q x).v else (q x).c)
def site (left:Bool)(v:Places q left):Vertex:=by
  cases left with
  | true=>exact (q v.1).left v.2
  | false=>exact (q v.1).right v.2
theorem physical_record (L:Num s (fun x=>(q x).v))(C:Num s (fun x=>(q x).c))(M:Num s (fun x=>(q x).m))
    (head:Prints s (Target.header∘q))
    (dims:Prints s (fun x=>tuple ![(q x).s,(q x).w,(q x).ell]))
    (V:∀side,Prints (rawSites s q side) (fun v=>(site q side v).spec))
    (E:Prints (WordClass.Physical.indexed s (fun x=>(q x).m)) (fun v=>((q v.1).edge v.2).spec)):
    Prints s (Target.source∘q):=by
  have l:=frames (fun (x:X) i=>((q x).left i).spec) L (V true)
  have r:=frames (fun (x:X) i=>((q x).right i).spec) C (V false)
  have e:=frames (fun (x:X) i=>((q x).edge i).spec) M E
  exact head.both ((dims.both l).both ((dims.both r).both (dims.both e)))
end Target
end Paper7.OrdinaryMenuProbe
#print axioms Paper7.OrdinaryMenuProbe.Vertex.record_from
#print axioms Paper7.OrdinaryMenuProbe.Target.physical_record
