import Paper7.NativeValueAllAddressed
import Paper7.NormalBarrierQuotientFoldFiles
import Paper7.NativeDfsPrintedCharge

/-! A supplied stack of separately named addresses is read and evaluated
as a self-delimiting sequence. Its charge is polynomial in the sum of
the individual file lengths and the number of requests, including zero
requests and zero-length outputs. -/
noncomputable section
namespace Paper7.NativeValueOracle.Addresses
open NativeDfsControl NativeDfsControl.Files NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation CircuitLanguages.Relativized ReductionLanguages
set_option maxHeartbeats 700000
attribute [local irreducible] Computes Prints

variable (A:Family)
def framed (x:Files.Word):Files.Word:=pair x []
theorem flat (xs:List Files.Word):FoldFiles.frames xs=xs.flatMap framed:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [FoldFiles.frames,List.flatMap_cons,←ih,framed,Files.pair,Counter.Tagged.pairWord,List.append_nil,List.append_assoc]

theorem frame_length (xs:List Files.Word): (FoldFiles.frames xs).length=2*(xs.map List.length).sum+xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [FoldFiles.frames,NativeDfsLeaf.Product.pair_size,ih,List.map_cons,List.sum_cons,List.length_cons]
    omega

def sourceList (xs:List A.Index):Files.Word:=FoldFiles.frames (xs.map A.source)
def values (xs:List A.Index):Files.Word:=FoldFiles.frames (xs.map A.value)
def acc (xs:List A.Index) (j:ℕ):Files.Word:=values A (xs.take j)

theorem step (op:A.FP):Computes (FoldFiles.ask (List.map A.source) (acc A)) (FoldFiles.got (List.map A.source) (acc A)):=by
  let ls:=List.map A.source;let raw:=FoldFiles.ask ls (acc A)
  let idx:=fun p:FoldFiles.Live ls=>(p.1.get ⟨p.2.val,by simpa [ls] using p.2.isLt⟩)
  have one:Prints raw (fun p=>A.source (idx p)):=(copy raw).first.congr (fun p=>by simp [ls,idx])
  have ans:=one.then_ (op.reindex idx)
  apply ((copy raw).second.append (ans.both (constant raw []))).computes.congr
  intro p
  have lt:p.2.val<p.1.length:=by simpa [ls] using p.2.isLt
  change acc A p.1 p.2.val++framed (A.value (idx p))=values A (p.1.take (p.2.val+1))
  rw [List.take_succ_eq_append_getElem lt]
  simp only [acc,values,flat,List.map_append,List.flatMap_append,List.map_singleton,List.flatMap_singleton,idx,List.get_eq_getElem]

theorem cell_bound {xs:List Files.Word} {x:Files.Word} (h:x∈xs):x.length≤(FoldFiles.frames xs).length:=by
  induction xs with
  | nil=>simp at h
  | cons y ys ih=>
    rw [FoldFiles.frames,NativeDfsLeaf.Product.pair_size]
    rcases List.mem_cons.mp h with eq|later
    · subst x;omega
    · have:=ih later;omega

theorem frame_bound (xs:List Files.Word) (L:ℕ) (h:∀x∈xs,x.length≤L):
    (FoldFiles.frames xs).length≤xs.length*(2*L+1):=by
  induction xs with
  | nil=>simp [FoldFiles.frames]
  | cons x xs ih=>
    have small:=h x List.mem_cons_self
    have tail_:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    rw [FoldFiles.frames,NativeDfsLeaf.Product.pair_size,List.length_cons]
    rw [Nat.succ_mul xs.length (2*L+1)]
    omega

theorem list_fp (op:A.FP):Prints (sourceList A) (values A):=by
  obtain ⟨C,e,length_⟩:=op.size_bound
  let ls:=List.map A.source;let src:=FoldFiles.base ls (acc A)
  have poly:PolyBound (fun n=>n*(2*(C*(n+1)^e)+1)):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,d,bill⟩:=poly
  have small (xs:List A.Index) (j:ℕ) (_:j≤(ls xs).length):(acc A xs j).length≤K*((src xs).length+1)^d:=by
    let n:=(src xs).length;let L:=C*(n+1)^e
    have inp:(sourceList A xs).length≤n:=by
      change (FoldFiles.frames (ls xs)).length≤(pair (FoldFiles.frames (ls xs)) _).length
      rw [NativeDfsLeaf.Product.pair_size];omega
    have count:xs.length≤n:=by
      have:=FoldFiles.length_ (ls xs)
      simpa only [ls,List.length_map] using this.trans inp
    have each_:∀y∈(xs.take j).map A.value,y.length≤L:=by
      intro y hy;obtain ⟨a,old,rfl⟩:=List.mem_map.mp hy
      have within: (A.source a).length≤n:=(cell_bound (List.mem_map_of_mem (f:=A.source) (List.mem_of_mem_take old))).trans inp
      exact (length_ a).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right within 1) e))
    have upper:=frame_bound ((xs.take j).map A.value) L each_
    have trunc:((xs.take j).map A.value).length≤n:=by simp only [List.length_map,List.length_take];exact (Nat.min_le_right ..).trans count
    exact upper.trans ((Nat.mul_le_mul_right _ trunc).trans (bill n))
  have prepared:Prints (sourceList A) src:=(copy (sourceList A)).both (constant (sourceList A) [])
  apply (prepared.then_ (Capped.totalize (FoldFiles.polynomial ls (acc A) (step A op) K d small))).congr
  intro xs;simp only [ls,acc,List.length_map,List.take_length]

theorem all_list (S:Scope) (T:SourceTables S) (h:CountsInFP):Prints (sourceList S.all) (values S.all):=
  list_fp S.all ((all_iff S T).mpr h)

end Paper7.NativeValueOracle.Addresses
#print axioms Paper7.NativeValueOracle.Addresses.frame_length
#print axioms Paper7.NativeValueOracle.Addresses.all_list
