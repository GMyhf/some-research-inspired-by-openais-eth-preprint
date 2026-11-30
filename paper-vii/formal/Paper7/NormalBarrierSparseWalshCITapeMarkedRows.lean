import Paper7.NormalBarrierSparseWalshCITapeParallelStage
import Paper7.NormalBarrierSparseWalshCITapeMapStage
import Paper7.NormalBarrierSparseWalshCITapeShortFiles

/-! Two long record streams occupy one tape. Each stream can be retained,
marked, or read independently at linear cost in the total number of
bytes, including when either stream is empty. -/
namespace Paper7.NormalBarrier.SparseWalshCI.MarkedRows
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform MainUniform.Numbers
def compact {α:Type} (s:α→Word) (rs:α→List Word):Prop:=∃A e:ℕ,∀a,∀r∈rs a,r.length≤A*((s a).length+1)^e
theorem bounded {α:Type} {s:α→Word} {rs:α→List Word} {M:α→ℕ} (w:N s M) (fit:∀a,∀r∈rs a,r.length≤M a):compact s rs:=by
  obtain ⟨A,e,h⟩:=LinearPipeline.shortNat w;exact ⟨A,e,fun a r hr=>(fit a r hr).trans (h a)⟩
theorem mapped {α I:Type} (s:α→Word) (f:MapRows.Spec I) (rs:α→List I) (hd:Computes f.row f.header) (em:Computes f.row f.emit)
    (small:compact s (fun a=>(rs a).map f.row)):LinearPipeline.Stage s (fun a=>MapRows.file f (rs a)) (fun a=>MapRows.result f (rs a)) := by
  obtain ⟨K,k,size⟩:=small
  obtain ⟨D,o,A,e,h⟩:=MapRows.physical f hd em
  have poly:PolyBound (fun n=>A*(K*(n+1)^k+1)^e):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨P,p,fee⟩:=poly
  refine ⟨D,o,P,p,?_⟩;intro a
  obtain ⟨u,cu,stop⟩:=h (K*((s a).length+1)^k) (rs a) (fun r hr=>size a _ (List.mem_map_of_mem hr))
  exact ⟨u,cu.trans (Nat.mul_le_mul_left _ (fee (s a).length)),stop⟩
def tagged (b:Bool) (r:Word):Word:=b::r
def mark (b:Bool):MapRows.Spec Word:=⟨id,fun _=>[],fun r=>Scratch.Map.record (tagged b r)⟩
def split (b:Bool):MapRows.Spec (Bool×Word):=⟨fun r=>tagged r.1 r.2,fun _=>[],
  fun r=>if r.1=b then Scratch.Map.record r.2 else []⟩
def items (f:MapRows.Spec I) (rs:List I) (empty:∀r,f.header r=[]):MapRows.result f rs=rs.flatMap f.emit:=by
  cases rs with
  | nil=>rfl
  | cons r rs=>simp [MapRows.result,empty]
theorem mark_local (b:Bool):Computes (mark b).row (mark b).emit :=
  TapeGroup.boxed ((constant id [b]).computes.append (copy id).computes)
theorem split_local (b:Bool):Computes (split b).row (split b).emit := by
  let s:Bool×Word→Word:=(split b).row
  have all_:Computes s s:=(copy s).computes
  have head_:Computes s (fun r=>[r.1]):=ShortFiles.front all_
  have tail:Computes s (fun r=>r.2):=ShortFiles.tail_ all_
  have row_:=TapeGroup.boxed tail;have empty:Computes s (fun _=>[]):=(constant s []).computes
  cases b
  · apply (Loops.choose head_ empty row_).congr;intro r;cases r with | mk f l=>cases f <;>rfl
  · apply (Loops.choose head_ row_ empty).congr;intro r;cases r with | mk f l=>cases f <;>rfl
def stream (b:Bool) (rs:List Word):=Scratch.Map.records (rs.map (tagged b))
def packet (left right:List Word):=stream false left++stream true right
theorem markStage {α:Type} (src:α→Word) (rs:α→List Word) (b:Bool) (small:compact src rs):
    LinearPipeline.Stage src (fun a=>Scratch.Map.records (rs a)) (fun a=>stream b (rs a)) := by
  have h:=mapped src (mark b) rs (constant _ []).computes (mark_local b) (by simpa [mark] using small)
  have x (a:α):MapRows.file (mark b) (rs a)=Scratch.Map.records (rs a):=by simp [MapRows.file,mark]
  have y (a:α):MapRows.result (mark b) (rs a)=stream b (rs a):=by
    rw [items _ _ (fun _=>rfl)];simp only [stream,Scratch.Map.records,List.flatMap_map];rfl
  rw [funext x,funext y] at h;exact h
def labels (a b:List Word):=a.map (Prod.mk false)++b.map (Prod.mk true)
theorem source (b:Bool) (x y:List Word):MapRows.file (split b) (labels x y)=packet x y:=by
  simp only [MapRows.file,labels,List.map_append,List.map_map,packet,stream,Scratch.Map.records,List.flatMap_append];rfl
theorem taking (b:Bool) (x y:List Word):MapRows.result (split b) (labels x y)=Scratch.Map.records (if b then y else x) := by
  rw [items _ _ (fun _=>rfl)];cases b <;>
    simp [labels,split,Scratch.Map.records,List.flatMap_map]
theorem splitSmall {α:Type} {src:α→Word} {x y:α→List Word} (a:compact src x) (b:compact src y) (f:Bool):
    compact src (fun i=>(labels (x i) (y i)).map (split f).row) := by
  obtain ⟨A,e,ha⟩:=a;obtain ⟨B,d,hb⟩:=b
  have poly:PolyBound (fun n=>1+A*(n+1)^e+B*(n+1)^d):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨P,k,fee⟩:=poly
  refine ⟨P,k,?_⟩;intro i r hr
  obtain ⟨j,mem,rfl⟩:=List.mem_map.mp hr
  apply le_trans _ (fee (src i).length)
  rcases List.mem_append.mp mem with l|l
  · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp l;have z:=ha i w hw;change w.length+1≤1+A*((src i).length+1)^e+B*((src i).length+1)^d;omega
  · obtain ⟨w,hw,rfl⟩:=List.mem_map.mp l;have z:=hb i w hw;change w.length+1≤1+A*((src i).length+1)^e+B*((src i).length+1)^d;omega
theorem half {α:Type} (src:α→Word) (x y:α→List Word) (smallX:compact src x) (smallY:compact src y) (b:Bool):
    LinearPipeline.Stage src (fun a=>packet (x a) (y a)) (fun a=>Scratch.Map.records (if b then y a else x a)) := by
  have h:=mapped src (split b) (fun a=>labels (x a) (y a)) (constant _ []).computes (split_local b) (splitSmall smallX smallY b)
  rw [funext (fun a=>source b (x a) (y a)),funext (fun a=>taking b (x a) (y a))] at h;exact h
theorem store {α:Type} {s x:α→Word} {left right:α→List Word}
    (l:LinearPipeline.Stage s x (fun a=>Scratch.Map.records (left a))) (r:LinearPipeline.Stage s x (fun a=>Scratch.Map.records (right a)))
    (cl:compact s left) (cr:compact s right):LinearPipeline.Stage s x (fun a=>packet (left a) (right a)):=
  LinearPipeline.append (LinearPipeline.trans l (markStage s left false cl)) (LinearPipeline.trans r (markStage s right true cr))

end Paper7.NormalBarrier.SparseWalshCI.MarkedRows
#print axioms Paper7.NormalBarrier.SparseWalshCI.MarkedRows.half
#print axioms Paper7.NormalBarrier.SparseWalshCI.MarkedRows.store

