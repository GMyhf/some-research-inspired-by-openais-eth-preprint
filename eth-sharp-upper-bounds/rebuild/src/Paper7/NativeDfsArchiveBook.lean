import Paper7.NativeDfsArchiveLookup
/-! Encode a variable-length list of creation frames. Filtering its
actual annotated byte stream by the full requested key recovers
every matching payload in original append order, including zero bits. -/
noncomputable section
namespace Paper7.NativeDfsControl.Archive
open NativeDfsControl.Files NativeMoment
abbrev Key (B:ℕ):=Fin B→Bool
abbrev Cell (B:ℕ):=Key B×Bool
abbrev Frame (B:ℕ):=Key B×List Bool
def stamp (k:List Bool) (data:List Bool):List Bool:=data.flatMap (fun b=>k++[b])
def book (fs:List (Frame B)):List Bool:=fs.flatMap (fun f=>stamp (List.ofFn f.1) f.2)
def read_ (k:Key B) (fs:List (Frame B)):List Bool:=fs.flatMap (fun f=>if k=f.1 then f.2 else [])
def allCells (fs:List (Frame B)):List (Cell B):=fs.flatMap (fun f=>f.2.map (fun b=>(f.1,b)))
def fetch (l:List (Cell B)) (i:ℕ):Cell B:=l[i]?.getD ((fun _=>false),false)
def table (k:Key B) (l:List (Cell B)):Query:=⟨B,l.length,k,fun j=>(fetch l j).1,fun j=>(fetch l j).2⟩

theorem numbered (l:List (Cell B)) (f:Cell B→List Bool):
    (List.range l.length).flatMap (fun i=>f (fetch l i))=l.flatMap f:=by
  rw [←List.map_coe_finRange l.length,List.flatMap_map]
  have eq:((List.finRange l.length).map (fun i=>fetch l i.val))=l:=by
    apply List.ext_getElem <;>simp [fetch]
  rw [←List.flatMap_map,eq]

theorem bank (k:Key B) (l:List (Cell B)):(table k l).bank=l.flatMap (fun c=>List.ofFn c.1++[c.2]):=
  numbered l (fun c=>List.ofFn c.1++[c.2])
theorem answer (k:Key B) (l:List (Cell B)):(table k l).answer=l.flatMap (fun c=>if k=c.1 then [c.2] else []):=
  numbered l (fun c=>if k=c.1 then [c.2] else [])

theorem from_book (fs:List (Frame B)) (k:Key B):(table k (allCells fs)).bank=book fs:=by
  rw [bank,allCells,book,List.flatMap_assoc];apply List.flatMap_congr;intro f _;rw [List.flatMap_map];rfl
theorem from_read (fs:List (Frame B)) (k:Key B):(table k (allCells fs)).answer=read_ k fs:=by
  rw [answer,allCells,read_,List.flatMap_assoc];apply List.flatMap_congr;intro f _;rw [List.flatMap_map]
  by_cases found:k=f.1
  · simp only [found,if_true,List.flatMap_singleton'] 
  · simp [found]

theorem read_book {α:Type u} (B:α→ℕ) (keys:(i:α)→Key (B i)) (fs:(i:α)→List (Frame (B i))):
    Prints (fun i=>pair (List.ofFn (keys i)) (book (fs i))) (fun i=>read_ (keys i) (fs i)):=by
  have parsed:=lookup.reindex (fun i=>table (keys i) (allCells (fs i)))
  change Prints (fun i=>pair (List.ofFn (keys i)) ((table (keys i) (allCells (fs i))).bank))
    (fun i=>(table (keys i) (allCells (fs i))).answer) at parsed
  simpa only [from_book,from_read] using parsed

end Paper7.NativeDfsControl.Archive
#print axioms Paper7.NativeDfsControl.Archive.read_book
