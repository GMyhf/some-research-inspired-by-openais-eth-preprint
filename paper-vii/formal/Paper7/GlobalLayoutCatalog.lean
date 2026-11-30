import Paper7.WordClassAdvice
import Paper7.NativeValueCNFHeader
import Paper7.NativeValueProbeDirectOriginal
import Paper7.NativeDfsCreationRoot

/-! A deterministic root evaluator for every bounded-arity source table.
The descriptor contains precisely local vertex values on incident words.
The machine reads the actual vertex address, port arity and assignment
from the physically framed original DFS request. -/
noncomputable section
namespace Paper7.GlobalLayout.Catalog
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsActive.History WordClass.Physical
open NativeDfsNetwork NativeDfsLeaf.LocalCall NormalBarrier.QuotientRecovery CircuitLanguages CircuitEncoding.Code
open NativeDfsLeaf NativeBinary PermissionCoordinateInput
attribute [local irreducible] Prints Computes
open scoped Classical

def bank (F:Files.Word→Files.Word) (d:ℕ):List Files.Word:=List.ofFn (fun i:Fin (2^d)=>F (field d i.val))
def ports (F:Files.Word→Files.Word) (d:ℕ):List Files.Word:=List.ofFn (fun j:Fin (d+1)=>FoldFiles.frames (bank F j))
def vertices (F:Fin v→Files.Word→Files.Word) (d:ℕ):List Files.Word:=List.ofFn (fun i=>FoldFiles.frames (ports (F i) d))
def descriptor (F:Fin v→Files.Word→Files.Word) (d:ℕ):=FoldFiles.frames (vertices F d)

structure Job where
  pop:ℕ
  depth:ℕ
  table:Fin pop→Files.Word→Files.Word
  vertex:Fin pop
  w:ℕ
  fit:vertex.val<2^w
  bits:Files.Word
  degree:bits.length≤depth

def file (j:Job):=pair (descriptor j.table j.depth) (pair (field j.w j.vertex.val) j.bits)
def output (j:Job):=j.table j.vertex j.bits
def vertexIx (j:Job):Fin (vertices j.table j.depth).length:=⟨j.vertex.val,by simpa only [vertices,List.length_ofFn] using j.vertex.isLt⟩
def lenIx (j:Job):Fin (ports (j.table j.vertex) j.depth).length:=⟨j.bits.length,by simpa only [ports,List.length_ofFn] using Nat.lt_succ_of_le j.degree⟩
def bitIx (j:Job):Fin (bank (j.table j.vertex) j.bits.length).length:=⟨BinaryIndex.value j.bits,by simpa only [bank,List.length_ofFn] using FiniteThreshold.number_lt j.bits.get⟩

theorem read_:Prints file output:=by
  let root:=copy file
  have data:Prints file (fun j=>descriptor j.table j.depth):=root.first
  have ids:Prints file (fun j=>field j.w j.vertex.val):=root.second.first
  have bits:Prints file Job.bits:=root.second.second
  have n:=frame_count (xs:=fun j:Job=>vertices j.table j.depth) data
  have name:Num file (fun j=>j.vertex.val):=by
    apply (CNFPad.bounded_number file _ _ ids n (fun j=>?_)).congr
    · intro j;rw [BinaryIndex.field_val _ _ j.fit]
    · rw [BinaryIndex.field_val _ _ j.fit];simpa only [vertices,List.length_ofFn] using j.vertex.isLt.le
  have item_:Prints file (fun j=>FoldFiles.frames (ports (j.table j.vertex) j.depth)):=
    (item data vertexIx name).congr (fun j=>by simp only [vertices,vertexIx,Fin.getElem_fin,List.getElem_ofFn])
  have bucket:Prints file (fun j=>FoldFiles.frames (bank (j.table j.vertex) j.bits.length)):=
    (item item_ lenIx bits.length_).congr (fun j=>by simp only [ports,lenIx,Fin.getElem_fin,List.getElem_ofFn])
  have cap:=frame_count (xs:=fun j:Job=>bank (j.table j.vertex) j.bits.length) bucket
  have pos:=CNFPad.bounded_number file Job.bits _ bits cap (fun j=>(bitIx j).isLt.le)
  exact (item bucket bitIx pos).congr (fun j=>by simp only [bank,bitIx,Fin.getElem_fin,List.getElem_ofFn,BinaryIndex.own,output])

theorem size_ (F:Fin v→Files.Word→Files.Word) (d L:ℕ)
    (small:∀i b,b.length≤d→(F i b).length≤L):
    (descriptor F d).length≤v*(2*((d+1)*(2*(2^d*(2*L+1))+1))+1):=by
  apply (WordClass.Advice.frames_small (vertices F d) _ ?_).trans_eq (by rw [vertices,List.length_ofFn])
  intro a ha;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
  apply (WordClass.Advice.frames_small (ports (F i) d) _ ?_).trans_eq (by rw [ports,List.length_ofFn])
  intro a ha;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ha
  apply (WordClass.Advice.frames_small (bank (F i) j.val) L ?_).trans
  · rw [bank,List.length_ofFn];exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  · intro y hy;obtain ⟨k,rfl⟩:=List.mem_ofFn.mp hy;apply small;simp only [field_length];omega

end Paper7.GlobalLayout.Catalog
#print axioms Paper7.GlobalLayout.Catalog.read_
#print axioms Paper7.GlobalLayout.Catalog.size_
