import Paper7.NativeDfsLinkFile

/-! Carry a live parent directory through the original chooser on one
ordinary machine. The returned child geometry and its normalized
creation-address file share the same output and stopping time. -/
noncomputable section
namespace Paper7.NativeDfsNetwork.Directory.Creation
open NativePhysicalSlots NativePhysicalSlots.Packing NativePhysicalSlots.File NativeDfsNetwork.Scan NativeGraphTrial NativeGraphLabels
open NativeGraphMeasure NativeGraphTable CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeDfsSchedule

theorem packed_poly {D:Decider} {o:Fin D.k} {f:Input→Input} {A e:ℕ} (pr:PrintsWithin D o f (fun n=>A*(n+1)^e)):
    ∃B d,PrintsWithin (PairMedia.pack D o) (PairMedia.port D o) (PairMedia.combined f) (fun n=>B*(n+1)^d):=by
  let p:=fun n=>A*(n+1)^e;let s:=fun n=>n+p n
  have poly:PolyBound p:=⟨A,e,fun _=>le_rfl⟩
  have size:∀x,(f x).1≤s x.1:=fun x=>Decoder.size (pr x)
  have clock:=PairMedia.packed D o f p s pr size
  obtain ⟨B,d,bound⟩:=PairMedia.polynomial poly (PolyBound.add PolyBound.identity poly)
  refine ⟨B,d,?_⟩;intro x;obtain ⟨j,hj,run_⟩:=clock x
  exact ⟨j,hj.trans (bound _),run_⟩

def info (x:Fin E→Fin V) (y:Fin E→Fin H) (d:Fin a) (g:Fin 64) (next B dep:ℕ) (ps:ℕ→Origin):Assemble.Instance where
  W:=sum_ E V H a
  B:=B
  depth:=dep
  P:=V+H
  n:=childV (rowGroup x y d) (colGroup x y d) g+packets (graphTag x y a)
  geo:=File.Named.geometry x y d g next
  r:=refs (rowGroup x y d) (colGroup x y d) g
  p:=ps

theorem answer (x:Fin E→Fin V) (y:Fin E→Fin H) (d:Fin a) (g:Fin 64) (next B dep:ℕ) (ps:ℕ→Origin):
    (info x y d g next B dep ps).answer=File.Named.data x y d g next:=by
  change Fields.unary _++Counter.Tagged.pairWord _ (rowsOf _ _ _)=Fields.unary _++Counter.Tagged.pairWord _ (directory _ x y d g)
  dsimp only [info];rw [rows_named]

def metadata (B dep P:ℕ) (p:ℕ→Origin):List Bool:=Fields.unary B++(Fields.unary dep++savedFile B P p)

theorem original:∃Z:Decider,∃o:Fin Z.k,∃F:Input→Input,∃A b:ℕ,PrintsWithin Z o F (fun n=>A*(n+1)^b) ∧
    ∀E V H s δ j rv re (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X:Fin E→Bool)
    (t:NativeMesh.Points (NativePrinted.exponent (s/δ).log2 j) (NativePrinted.levels (s/δ).log2 j)) (g:Fin 64) (ps:ℕ→Origin),
    0<δ→6≤(s/δ).log2→NativePrinted.leafThreshold s (s/δ).log2<E→
    (∀v,Fintype.card {i:Fin E//x i=v}≤degree s δ)→(∀v,Fintype.card {i:Fin E//y i=v}≤degree s δ)→
    charge (V+H) E≤charge rv re→j+1<2^(originWidth rv re)→
    let B:=originWidth rv re;let next:=NativePrinted.exponent (s/δ).log2 (j+1);let d:=Point.layer t
    let req:=RawFamily.binarySource (by decide:8≤252) (NativeDfsSchedule.dims E V H s δ j t.val.val g.val) (rawEdges x y Y X)
    let m:=metadata B (j+1) (V+H) ps
    let src:=Fields.word (Counter.Tagged.pairWord (Fields.bits req) m)
    F src=Fields.word (info x y d g next B (j+1) ps).result:=by
  obtain ⟨P,p,first,A,b,proj,extract⟩:=Assemble.project
  obtain ⟨D,d,name,C,e,graph,write⟩:=File.Named.ordinary
  obtain ⟨R,r,last_,K,k,after_,resolve_⟩:=Assemble.ordinary
  obtain ⟨H,h,started⟩:=NativeGraphProgram.composed proj graph
  obtain ⟨L,l,paired⟩:=packed_poly started
  obtain ⟨J,i,all_⟩:=NativeGraphProgram.composed paired after_
  refine ⟨_,_,_,J,i,all_,?_⟩;intro E V H0 s δ j rv re x y Y X t g ps dp lg act dl dr fits live B next level req aux src
  let I:=info x y level g next B (j+1) ps
  have pk:packets (graphTag x y (NativePrinted.exponent (s/δ).log2 j))≤3*E:=(File.sizes E V H0 s δ j x y dp lg act dl dr).2.1
  have good:I.Valid:=⟨sizes_in_root x y level g fits pk,live⟩
  have original_:first src=req:=(extract (Fields.bits req) aux).trans (Fields.word_bits _)
  have reply:Fields.bits (name req)=I.answer:=(write _ _ _ _ _ _ x y Y X t g dp lg act dl dr).trans (answer x y level g next B (j+1) ps).symm
  have actual:PairMedia.combined (name∘first) src=Fields.word (I.file (Fields.bits req)):=by
    change Fields.word (Counter.Tagged.pairWord (Fields.bits (name (first src))) (Fields.bits src))=_
    rw [original_,reply];dsimp only [src];rw [Fields.bits_word];rfl
  change last_ (PairMedia.combined (name∘first) src)=_
  rw [actual];exact resolve_ I good (Fields.bits req)

end Paper7.NativeDfsNetwork.Directory.Creation
#print axioms Paper7.NativeDfsNetwork.Directory.Creation.original
