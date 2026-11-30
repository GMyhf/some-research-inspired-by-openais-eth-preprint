import Paper7.NormalBarrierSparseWalshCITapeParallelStage
import Paper7.NormalBarrierSparseWalshCITapeSignedMagnitude

/-! Typed rows travel through the same stable radix passes as their
physical sort tickets. Binary numeric keys are ordered by their actual
little-endian tape values. -/
namespace Paper7.NormalBarrier.SparseWalshCI.TypedSort
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation ReductionLanguages MainUniform.Numbers
def bit (f:I→Word) (j:ℕ) (x:I):=(f x)[j]?.getD false
def order (f:I→Word) (xs:List I):ℕ→List I
  | 0=>xs
  | j+1=>let old:=order f xs j;old.filter (fun x=>bit f j x==false)++old.filter (fun x=>bit f j x==true)
def ticket (f g:I→Word) (x:I):TapeRadix.Record_:=(f x,g x)
theorem sorted (f g:I→Word) (xs:List I) (k:ℕ):
    TapeRadix.order (xs.map (ticket f g)) k=(order f xs k).map (ticket f g) := by
  induction k with
  | zero=>rfl
  | succ n ih=>simp only [TapeRadix.order,TapeRadix.arrange,TapeRadix.group,order,ih,List.map_append,List.filter_map,
      Function.comp_def,TapeRadix.digit,ticket,bit]
theorem perm (f:I→Word) (xs:List I) (k:ℕ):(order f xs k).Perm xs := by
  induction k with
  | zero=>rfl
  | succ n ih=>
    have p:List.Perm (order f xs (n+1)) (order f xs n):=by
      simpa [order] using List.filter_append_perm (fun x=> !(bit f n x)) (order f xs n)
    exact p.trans ih
theorem output (f g:I→Word) (xs:List I) (k:ℕ):TapeSort.output k (xs.map (ticket f g))=Scratch.Map.records ((order f xs k).map g):=by
  rw [TapeSort.output,sorted,List.map_map];rfl
def value (k:ℕ) (q:Word):=TapeRadix.rank k (q,[])
theorem increasing (f:I→Word) (xs:List I) (k:ℕ):
    (order f xs k).Pairwise (fun x y=>value k (f x)≤value k (f y)) := by
  let empty:=fun _:I=>([]:Word);have h:=TapeRadix.ordered (xs.map (ticket f empty)) k
  rw [sorted,List.pairwise_map] at h;exact h

theorem digits (k n:ℕ) (r:TapeRadix.Record_) (packed:∀i<k,TapeRadix.digit i r=n.testBit i):
    TapeRadix.rank k r=n%2^k := by
  induction k with
  | zero=>simp [TapeRadix.rank,Nat.mod_one]
  | succ k ih=>
    rw [TapeRadix.rank,ih (fun i hi=>packed i (Nat.lt_succ_of_lt hi)),packed k (Nat.lt_succ_self k),Nat.mod_pow_succ]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have two:=Nat.mod_lt (n/2^k) (by decide:0<2)
    by_cases odd:n/2^k%2=1
    · simp [odd]
    · have zero:n/2^k%2=0:=by omega
      simp [zero]
theorem numeric (k n:ℕ):value k (BitStream.low k n [])=n%2^k := by
  apply digits;intro i hi
  have length:i<(BitStream.low k n []).length:=by simpa only [BitStream.low_length,List.length_nil,Nat.add_zero] using hi
  change ((BitStream.low k n [])[i]?).getD false=n.testBit i
  rw [List.getElem?_eq_getElem length];simp only [Option.getD_some,NativeBinary.low_digits,List.getElem_ofFn]

theorem inputSize (k:ℕ) (rs:List TapeRadix.Record_):
    (TapeRadix.file rs).length+k+1≤(TapeFold.file TapeSort.setup k rs).length := by
  have bodies (xs:List TapeRadix.Record_):(TapeRadix.file xs).length≤(Scratch.Map.records (xs.map TapeSort.rowBytes)).length:=by
    induction xs with
    | nil=>simp [TapeRadix.file,Scratch.Map.records]
    | cons r rs ih=>
      change (TapeRadix.row r++TapeRadix.file rs).length≤(Scratch.Map.record (TapeSort.rowBytes r)++Scratch.Map.records (rs.map TapeSort.rowBytes)).length
      simp only [List.length_append,TapeSort.row_size,Scratch.Map.record,List.length_singleton,Scratch.Map.pairs_size,TapeSort.rowBytes,NativeDfsLeaf.Product.pair_size];omega
  have room:=bodies rs
  change _≤(Scratch.Map.record (tally k)++Scratch.Map.records (rs.map TapeSort.rowBytes)).length
  simp only [List.length_append,Scratch.Map.record,Scratch.Map.pairs_size,tally,List.length_replicate,List.length_singleton];omega
theorem stage {α:Type} (src:α→Word) (k M:α→ℕ) (rs:α→List TapeRadix.Record_)
    (size:N src M) (q:∀p,k p≤M p) (fit:∀p,∀r∈rs p,r.1.length=k p ∧ r.2.length≤M p):
    LinearPipeline.Stage src (fun p=>TapeFold.file TapeSort.setup (k p) (rs p)) (fun p=>TapeSort.output (k p) (rs p)) := by
  obtain ⟨D,o,A,a,f⟩:=TapeSort.sorted
  obtain ⟨J,j,width⟩:=LinearPipeline.shortNat size
  have poly:PolyBound (fun n=>A*(J*(n+1)^j+1)^a):=by repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨K,e,price⟩:=poly
  refine ⟨D,o,K,e,?_⟩;intro p
  obtain ⟨t,pt,st⟩:=f (k p) (M p) (rs p) (q p) (fit p)
  exact ⟨t,pt.trans (Nat.mul_le_mul ((inputSize _ _).trans (Nat.le_succ _))
    ((Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.succ_le_succ (width p)) a)).trans (price _))),st⟩

end Paper7.NormalBarrier.SparseWalshCI.TypedSort
#print axioms Paper7.NormalBarrier.SparseWalshCI.TypedSort.numeric
#print axioms Paper7.NormalBarrier.SparseWalshCI.TypedSort.stage

