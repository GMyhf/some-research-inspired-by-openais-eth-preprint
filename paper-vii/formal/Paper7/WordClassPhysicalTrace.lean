import Paper7.WordClassPhysicalCommit

noncomputable section
namespace Paper7.WordClass.Physical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation WordSimulation
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 850000

theorem cell_length (r:Cell p):(cellFile r).length=3*p+4:=by
  simp [cellFile,NativeDfsLeaf.Product.pair_size];omega

theorem memory_length (rs:Fin m→Cell p):(cacheFile m rs).length=m*(6*p+9):=by
  induction m with
  | zero=>simp [cacheFile,cellList,FoldFiles.frames]
  | succ m ih=>
    have eq:rs=Fin.cases (rs 0) (fun i=>rs i.succ):=by funext i;refine Fin.cases rfl (fun _=>rfl) i
    rw [eq,current_cache,List.length_append,ih]
    simp [NativeDfsLeaf.Product.pair_size,cell_length,Nat.succ_mul];omega

theorem frame_length (f:Frame p k c m):(frameFile f).length=
    2*k+4*p+(2*c+m)*(6*p+9)+4 := by
  simp only [frameFile,NativeDfsLeaf.Product.pair_size,List.length_ofFn,memory_length]
  ring

theorem repeat_frames (s:W) (n:ℕ):FoldFiles.frames (List.replicate n s)=(List.range n).flatMap (fun _=>pair s []) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.replicate_succ',frames_append,List.range_succ,List.flatMap_append,List.flatMap_singleton,ih];rfl

theorem repeat_file {α:Type} {src:α→W} {xs:α→W} {n:α→ℕ} (row:Prints src xs) (times:Num src n) :
    Prints src (fun a=>FoldFiles.frames (List.replicate (n a) (xs a))) := by
  let s:=indexed src n
  have one:=((copy s).first.then_ (row.reindex Sigma.fst)).both (constant s [])
  apply (ChoiceGrid.collect src n (fun a _=>pair (xs a) []) times one).congr
  intro a;rw [repeat_frames,←List.map_coe_finRange,List.flatMap_map]

structure Trace where
  n : ℕ
  d : ProgramFile
  T : ℕ
  x : Fin n→Bool

namespace Trace

def steps (v:Trace):=List.replicate v.T (stepRecord v.d)
def state (v:Trace) (j:ℕ):=frameFile (executeTrace v.d (start v.d v.x) j)
def tick (p:FoldFiles.Live steps):Tick:=⟨p.1.d,p.1.d.code.length,p.1.d.memory.length+p.2.val,
  executeTrace p.1.d (start p.1.d p.1.x) p.2.val⟩

theorem advance : Computes (FoldFiles.ask steps state) (FoldFiles.got steps state):=by
  have source:Prints (FoldFiles.ask steps state) (Tick.source∘tick):=(copy _).congr (fun p=>by
    simp [FoldFiles.ask,steps,Tick.source,tick,state])
  exact (source.then_ (Tick.run.reindex tick)).computes

theorem short (v:Trace) (j:ℕ) (in_:j≤(steps v).length):
    (state v j).length≤16*((FoldFiles.base steps state v).length+1)^2 := by
  let N:=(FoldFiles.base steps state v).length
  have budget : N=2*(FoldFiles.frames (steps v)).length+(state v 0).length+1:=NativeDfsLeaf.Product.pair_size ..
  have clock:=FoldFiles.length_ (steps v)
  have orig:width v.d≤(state v 0).length:=by rw [state,frame_length];omega
  have grow:(state v j).length=(state v 0).length+j*(6*width v.d+9):=by
    simp only [state,frame_length];ring
  have jcap:j≤N:=by omega
  have wcap:width v.d≤N:=by omega
  have product:=Nat.mul_le_mul jcap (show 6*width v.d+9≤6*N+9 by omega)
  change (state v j).length≤16*(N+1)^2
  nlinarith [Nat.zero_le (N*N)]

theorem run : Prints (FoldFiles.base steps state) (fun v=>state v v.T) := by
  apply (Capped.totalize (FoldFiles.polynomial steps state advance 16 2 short)).congr
  intro v;simp [steps]

end Trace
end Paper7.WordClass.Physical
#print axioms Paper7.WordClass.Physical.Trace.run
