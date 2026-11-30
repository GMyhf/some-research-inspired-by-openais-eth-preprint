import Paper7.NativeDfsArchiveIndex
/-! A creation-frame request starts at the archive/creation-address
file returned by the geometry, so it can directly serve the single
vertex call of the full physical leaf contraction. Current arithmetic
metadata, both pointer fields, and ordered spin bits are preserved. -/
noncomputable section
namespace Paper7.NativeDfsControl.Archive
open NativeDfsControl.Files FiniteThreshold CircuitEncoding.Code

structure Address where
  width:ℕ
  count:ℕ
  depth:ℕ
  vertex:ℕ
  live:depth<count
  bounded:count≤2^width
  frame:ℕ→List Bool
  work:List Bool
  spins:List Bool

def media (work:List Bool) (w count:ℕ) (fs:ℕ→List Bool):List Bool:=
  pair work (pair (tally w) (book (frames w count fs)))
def Address.source (a:Address):List Bool:=pair (media a.work a.width a.count a.frame)
  ((CircuitEncoding.Code.field a.width a.depth++CircuitEncoding.Code.field a.width a.vertex)++a.spins)
def Address.out (a:Address):List Bool:=pair (a.frame a.depth) (pair a.work (pair (CircuitEncoding.Code.field a.width a.vertex) a.spins))

theorem accessed:Prints Address.source Address.out:=by
  let q:=copy Address.source;have w:=q.first.second.first
  have raw:Prints Address.source (fun a=>CircuitEncoding.Code.field a.width a.depth++(CircuitEncoding.Code.field a.width a.vertex++a.spins)):=
    q.second.congr (fun _=>List.append_assoc ..)
  have fields_:=(w.both raw).then_ (splitAt_ _ _ _ (fun a=>by simp only [tally,List.length_replicate,field_length]))
  have tail:=(w.both fields_.second).then_ (splitAt_ _ _ _ (fun a=>by simp only [tally,List.length_replicate,field_length]))
  have sheet:=q.first.second.second
  let fs:=fun a:Address=>frames a.width a.count a.frame;let keys:=fun a:Address=>digits a.width a.depth
  have decoded:Prints Address.source (fun a=>a.frame a.depth):=
    ((fields_.first.both sheet).then_ (read_book Address.width keys fs)).congr (fun a=>slot _ _ _ _ a.live a.bounded)
  exact decoded.both (q.first.first.both tail)

theorem movedTag {α:Type u} (b:α→Bool) (xs tail:α→Word):
    Prints (fun i=>pair (b i::xs i) (tail i)) (fun i=>b i::pair (xs i) (tail i)):=by
  let src:=fun i=>pair (b i::xs i) (tail i)
  have key:=(copy src).first
  have tag:=key.then_ (NativeDfsLeaf.MaskFile.takeBit b xs)
  have args:=(key.then_ (dropOne b xs)).both (copy src).second
  exact tag.append args

end Paper7.NativeDfsControl.Archive
#print axioms Paper7.NativeDfsControl.Archive.accessed
