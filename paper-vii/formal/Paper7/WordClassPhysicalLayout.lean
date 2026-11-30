import Paper7.WordClassPhysicalLookup
import Paper7.WordClassTraceCircuit

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation
open WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

def pairSymbols (labels:Bool→A) (a b:List A) : List A := (List.replicate a.length (labels true)++[labels false])++(a++b)
def recordSymbols (labels:Bool→A) (r:CellPort p→A) : List A :=
  pairSymbols labels [r .live] (pairSymbols labels (List.ofFn fun i=>r (.key i)) (List.ofFn fun i=>r (.value i)))
def frameSymbols (labels:Bool→A) : List (List A)→List A
  | []=>[]
  | x::xs=>pairSymbols labels x (frameSymbols labels xs)
def cacheSymbols (labels:Bool→A) (m:ℕ) (rs:Fin m→CellPort p→A) : List A :=
  frameSymbols labels (((List.ofFn rs).reverse).map (recordSymbols labels))
def layout (labels:Bool→A) (f:FramePort p k c m→A) : List A :=
  pairSymbols labels (List.ofFn (fun i=>f (.reg i)))
    (pairSymbols labels (List.ofFn (fun i=>f (.instructionDefault i)))
     (pairSymbols labels (cacheSymbols labels c (fun j b=>f (.instruction j b)))
      (pairSymbols labels (List.ofFn (fun i=>f (.memoryDefault i))) (cacheSymbols labels m (fun j b=>f (.memory j b))))))

def frameFile (f:Frame p k c m) : W :=
  pair (List.ofFn (fun i=>f (.reg i)))
    (pair (List.ofFn (fun i=>f (.instructionDefault i)))
     (pair (cacheFile c (fun j b=>f (.instruction j b)))
      (pair (List.ofFn (fun i=>f (.memoryDefault i))) (cacheFile m (fun j b=>f (.memory j b))))))

theorem mappedPair (read:A→Bool) (labels:Bool→A) (good:∀b,read (labels b)=b) (a b:List A) :
    (pairSymbols labels a b).map read=pair (a.map read) (b.map read) := by
  simp [pairSymbols,Files.pair,Relativized.Counter.Tagged.pairWord,Fields.unary,good]

theorem mapOfFn (f:Fin n→A) (g:A→B):(List.ofFn f).map g=List.ofFn (g ∘ f):=by
  apply List.ext_getElem
  · simp
  · intro i h h';simp

theorem mappedFrames (read:A→Bool) (labels:Bool→A) (good:∀b,read (labels b)=b) (ls:List (List A)) :
    (frameSymbols labels ls).map read=FoldFiles.frames (ls.map (List.map read)) := by
  induction ls with
  | nil=>rfl
  | cons a as ih=>simp only [frameSymbols,mappedPair read labels good,List.map_cons,FoldFiles.frames,ih]

theorem mappedCell (read:A→Bool) (labels:Bool→A) (good:∀b,read (labels b)=b) (r:CellPort p→A) :
    (recordSymbols labels r).map read=cellFile (read∘r) := by
  simp only [recordSymbols,mappedPair read labels good,List.map_cons,List.map_nil,mapOfFn,cellFile]
  rfl

theorem mappedCache (read:A→Bool) (labels:Bool→A) (good:∀b,read (labels b)=b) (rs:Fin m→CellPort p→A) :
    (cacheSymbols labels m rs).map read=cacheFile m (fun i=>read∘rs i) := by
  simp only [cacheSymbols,mappedFrames read labels good,List.map_map,cacheFile,cellList]
  apply congrArg FoldFiles.frames
  have carries : List.ofFn (fun i=>read∘rs i)=(List.ofFn rs).map (fun f=>read∘f):=(mapOfFn rs (fun f=>read∘f)).symm
  rw [carries,←List.map_reverse,List.map_map]
  apply List.map_congr_left
  intro r _
  exact mappedCell read labels good r

theorem mappedLayout (read:A→Bool) (labels:Bool→A) (good:∀b,read (labels b)=b)
    (f:FramePort p k c m→A) : (layout labels f).map read=frameFile (read∘f) := by
  simp only [layout,mappedPair read labels good,mapOfFn,mappedCache read labels good,frameFile]
  rfl

def dictionary (x:Fin n→Bool):W:=false::true::List.ofFn x
def originName (n:ℕ) (o:Origin):ℕ:=if o.1 then if o.2<n then o.2+2 else 0 else if o.2=0 then 0 else 1
def originTemplate (d:ProgramFile) (n:ℕ):List ℕ:=layout Bool.toNat (originName n ∘ initialOrigin d)

theorem dictionary_read (x:Fin n→Bool) (o:Origin) : (dictionary x)[originName n o]?.getD false=origin n x o := by
  cases o with
  | mk a i=>cases a
            · by_cases z:i=0 <;> simp [dictionary,originName,origin,z]
            · by_cases in_:i<n <;> simp [dictionary,originName,origin,in_]

theorem origin_start (d:ProgramFile) (x:Fin n→Bool) (i:FramePort (width d) (registers d) d.code.length d.memory.length) :
    origin n x (initialOrigin d i)=start d x i := by
  cases i with
  | reg | instructionDefault | memoryDefault=>rfl
  | instruction j f | memory j f=>
    cases f with
    | key | value=>rfl
    | live=>simp [initialOrigin,cellOrigin,origin,start,cell]

theorem initial_file {α:Type} {s:α→W} (d:α→ProgramFile) (n:α→ℕ) (x:(a:α)→Fin (n a)→Bool)
    (template:Prints s (fun a=>names (originTemplate (d a) (n a)))) (input:Prints s (fun a=>List.ofFn (x a))) :
    Prints s (fun a=>frameFile (start (d a) (x a))) := by
  have table:Prints s (fun a=>dictionary (x a)):=(constant s [false,true]).append input
  apply (gather template table).congr
  intro a
  let g:=fun j:ℕ=>(dictionary (x a))[j]?.getD false
  have ok (b:Bool):g b.toNat=b:=by cases b <;> rfl
  rw [originTemplate,mappedLayout g Bool.toNat ok]
  congr 1;funext j
  exact (dictionary_read (x a) _).trans (origin_start (d a) (x a) j)

end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.initial_file
