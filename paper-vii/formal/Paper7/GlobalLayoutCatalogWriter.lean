import Paper7.GlobalLayoutCatalog
import Paper7.NativeValueAddressList
import Paper7.NativePublicNumberFiles

/-! Emit the original bounded-arity vertex descriptors strictly from the
source and its local entry rule. Only local port words up to the fixed
arity are enumerated. Graph-wide assignments never enter this file. -/
noncomputable section
namespace Paper7.GlobalLayout.CatalogWriter
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NormalBarrier.QuotientRecovery
open CircuitEncoding.Code NativeDfsLeaf NativePublicNumbers
attribute [local irreducible] Prints Computes

variable {A:Type}
def indexed (s:A→Files.Word) (n:A→ℕ) (v:Σa,Fin (n a)):=pair (s v.1) (tally v.2.val)

theorem frames {s:A→Files.Word} {n:A→ℕ} (f:(a:A)→Fin (n a)→Files.Word)
    (sz:Prints s (fun a=>tally (n a))) (one:Prints (indexed s n) (fun v=>f v.1 v.2)):
    Prints s (fun a=>FoldFiles.frames (List.ofFn (f a))):=by
  have each:=one.both (constant (indexed s n) [])
  apply (ChoiceGrid.collect s n (fun a i=>pair (f a i) []) sz each).congr
  intro a;rw [Addresses.flat,List.ofFn_eq_map,List.flatMap_map];rfl

variable (s:A→Files.Word) (n:A→ℕ) (F:(a:A)→Fin (n a)→Files.Word→Files.Word) (d:ℕ)
abbrev V:=(a:A)×Fin (n a)
abbrev L:=V n×Fin (d+1)
abbrev I:=(l:L n d)×Fin (2^l.2.val)
def vfile (v:V n):=indexed s n v
def lfile (l:L n d):=pair (vfile s n l.1) (tally l.2.val)
def ifile (i:I n d):=pair (lfile s n d i.1) (tally i.2.val)
abbrev Call:=V n×Files.Word
def request (c:Call n):=pair (vfile s n c.1) c.2
def value (c:Call n):=F c.1.1 c.1.2 c.2
def call (i:I n d):Call n:=(i.1.1,field i.1.2.val i.2.val)

theorem writer (nv:Prints s (fun a=>tally (n a))) (one:Prints (request s n) (value n F)):
    Prints s (fun a=>Catalog.descriptor (F a) d):=by
  have w:Prints (ifile s n d) (fun i=>tally i.1.2.val):=(copy (ifile s n d)).first.second
  have bits:Prints (ifile s n d) (fun i=>field i.1.2.val i.2.val):=
    binaryId _ _ _ w (copy (ifile s n d)).second (fun i=>i.2.isLt)
  have cell:Prints (ifile s n d) (value n F∘call n d):=
    ((copy (ifile s n d)).first.first.both bits).then_ (one.reindex (call n d))
  have power:Prints (lfile s n d) (fun l=>tally (2^l.2.val)):=
    power_from _ _ (fun _=>2^d) (fun l=>Nat.pow_le_pow_right (by decide) (by have:=l.2.isLt;omega))
      (copy (lfile s n d)).second (constant _ (tally (2^d)))
  have oneLen:Prints (lfile s n d) (fun l=>FoldFiles.frames (Catalog.bank (F l.1.1 l.1.2) l.2.val)):=
    frames (fun (l:L n d) i=>F l.1.1 l.1.2 (field l.2.val i.val)) power cell
  have oneVertex:Prints (vfile s n) (fun v=>FoldFiles.frames (Catalog.ports (F v.1 v.2) d)):=
    frames (fun (v:V n) (j:Fin (d+1))=>FoldFiles.frames (Catalog.bank (F v.1 v.2) j.val))
      (constant _ (tally (d+1))) (oneLen.reindex (fun p:Σ_:V n,Fin (d+1)=>(p.1,p.2)))
  exact frames (fun a i=>FoldFiles.frames (Catalog.ports (F a i) d)) nv oneVertex
end Paper7.GlobalLayout.CatalogWriter
#print axioms Paper7.GlobalLayout.CatalogWriter.writer
