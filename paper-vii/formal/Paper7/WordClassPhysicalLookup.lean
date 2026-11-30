import Paper7.WordClassPhysicalLists
import Paper7.WordClassPhysicalBits
import Paper7.WordSimulationMachine
import Paper7.NativeValueWordCompare

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def cellFile (r:Cell p) : W := pair [r .live] (pair (List.ofFn fun i=>r (.key i)) (List.ofFn fun i=>r (.value i)))
def cellList (m:ℕ) (rows:Fin m→Cell p):=(List.ofFn rows).reverse
def cacheFile (m:ℕ) (rows:Fin m→Cell p):=FoldFiles.frames ((cellList m rows).map cellFile)

def install (needle:WordSimulation.Word p) (old:WordSimulation.Word p) (cell:Cell p):WordSimulation.Word p:=
  if cell .live && decide (∀i,needle i=cell (.key i)) then fun i=>cell (.value i) else old

theorem lookup_rows (needle fallback:WordSimulation.Word p) (m:ℕ) (rows:Fin m→Cell p) :
    (cellList m rows).foldl (install needle) fallback=lookup needle fallback m rows := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    simp only [cellList,List.ofFn_succ,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    change install needle ((cellList m (fun i=>rows i.succ)).foldl (install needle) fallback) (rows 0)=_
    rw [ih];rfl

structure ReadCache where
  p : ℕ
  m : ℕ
  needle : WordSimulation.Word p
  fallback : WordSimulation.Word p
  cells : Fin m→Cell p

namespace ReadCache

def rows (z:ReadCache):=cellList z.m z.cells
def listing (z:ReadCache):=(rows z).map cellFile
def value (z:ReadCache) (j:ℕ):=((rows z).take j).foldl (install z.needle) z.fallback
def acc (z:ReadCache) (j:ℕ):=pair (List.ofFn z.needle) (List.ofFn (value z j))

theorem next (z:ReadCache) (j:Fin (rows z).length):value z (j.val+1)=install z.needle (value z j) (rows z)[j] := by
  simp only [value,List.take_succ_eq_append_getElem j.isLt,List.foldl_append,List.foldl_cons,List.foldl_nil,Fin.getElem_fin]

def entry (x:FoldFiles.Live listing):Cell x.1.p:=(rows x.1)[x.2.val]'(by simpa [listing] using x.2.isLt)
theorem realRow (x:FoldFiles.Live listing):(listing x.1)[x.2.val]=cellFile (entry x):=by simp [listing,entry]

theorem insert : Computes (FoldFiles.ask listing acc) (FoldFiles.got listing acc) := by
  let s:=FoldFiles.ask listing acc
  have c:Prints s (fun x=>cellFile (entry x)):=(copy s).first.congr realRow
  have src:= (copy s).second
  have key:=src.first
  have old:=src.second
  have equal_:Flag s (fun x=>decide (∀i,x.1.needle i=entry x (.key i))):=by
    let select:=fun x:FoldFiles.Live listing=>(List.ofFn x.1.needle,List.ofFn (fun i=>entry x (.key i)))
    apply ((key.both c.second.first).then_ (WordCompare.equal.reindex select)).congr
    intro x;simp [select,funext_iff]
  have hit:=lut (· && ·) c.first equal_
  have chosen:=NativeDfsLeaf.MaskFile.choose hit c.second.second old
  apply (key.both chosen).computes.congr
  intro x
  change Files.pair _ (if _ then _ else _)=Files.pair _ (List.ofFn (value x.1 (x.2.val+1)))
  rw [next x.1 ⟨x.2.val,by simpa [listing] using x.2.isLt⟩]
  unfold install
  split <;> split <;> first | rfl | contradiction

theorem run : Prints (fun z:ReadCache=>pair (cacheFile z.m z.cells) (pair (List.ofFn z.needle) (List.ofFn z.fallback)))
    (fun z=>List.ofFn (lookup z.needle z.fallback z.m z.cells)) := by
  have small (z:ReadCache) (j:ℕ) (_:j≤(listing z).length) :
      (acc z j).length≤1*((FoldFiles.base listing acc z).length+1)^1 := by
    simp [acc,FoldFiles.base,NativeDfsLeaf.Product.pair_size];omega
  have folded:=Capped.totalize (FoldFiles.polynomial listing acc insert 1 1 small)
  apply folded.second.congr
  intro z
  simp only [listing,List.length_map,value,List.take_length]
  exact congrArg List.ofFn (lookup_rows z.needle z.fallback z.m z.cells)

end ReadCache
end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.ReadCache.run
