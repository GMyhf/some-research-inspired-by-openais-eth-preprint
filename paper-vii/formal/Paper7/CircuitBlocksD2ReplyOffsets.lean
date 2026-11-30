import Paper7.CircuitBlocksD2PrimeRequests
import Paper7.CircuitBlocksBoundaryRankBank

namespace Paper7.CircuitBlocks.Boundary.Monomial.Batch
open CircuitLanguages.Relativized CircuitLanguages.Preparation
open NativeBinary
open scoped BigOperators

def odd (q:ℕ):Bool:=decide (q.Prime ∧ q≠2)
def sectionSize (n v q:ℕ):ℕ:=2*(n*(1+v*(q-2)))+1
def slotsAt (n v q k:ℕ):Bool:=odd q && decide (k<sectionSize n v q)
def before (n v:ℕ):ℕ→ℕ
  | 0=>0
  | q+1=>before n v q+(if odd q then sectionSize n v q else 0)

theorem section_mono (n v:ℕ) {q Q:ℕ} (h:q≤Q):sectionSize n v q≤sectionSize n v Q:=by
  unfold sectionSize
  apply Nat.add_le_add_right;apply Nat.mul_le_mul_left;apply Nat.mul_le_mul_left
  exact Nat.add_le_add_left (Nat.mul_le_mul_left v (Nat.sub_le_sub_right h 2)) 1

theorem counted_row (n v q k:ℕ):CompactRank.count (slotsAt n v q) k=
    if odd q then min k (sectionSize n v q) else 0:=by
  induction k with
  | zero=>simp [CompactRank.count]
  | succ k ih=>
    rw [CompactRank.count,ih]
    by_cases prime:odd q=true <;>by_cases little:k<sectionSize n v q <;>simp [slotsAt,prime,little] <;>omega

theorem flat_at (width:ℕ) (f:ℕ→ℕ→Bool) (q k:ℕ) (small:k<width):
    Ordinal.flat width f (q*width+k)=f q k:=by
  unfold Ordinal.flat
  rw [Nat.mul_comm q width,Nat.mul_add_div (by omega),Nat.div_eq_of_lt small,Nat.add_zero]
  simp [Nat.add_mod,Nat.mod_eq_of_lt small]

theorem prefix_cells (width:ℕ) (f:ℕ→ℕ→Bool) (q k:ℕ) (fit:k≤width):
    CompactRank.count (Ordinal.flat width f) (q*width+k)=CompactRank.count (Ordinal.flat width f) (q*width)+CompactRank.count (f q) k:=by
  induction k with
  | zero=>simp [CompactRank.count]
  | succ k ih=>
    rw [←Nat.add_assoc]
    change CompactRank.count (Ordinal.flat width f) (q*width+k)+(Ordinal.flat width f (q*width+k)).toNat=_+(CompactRank.count (f q) k+(f q k).toNat)
    rw [ih (by omega),flat_at width f q k (by omega),Nat.add_assoc]

theorem prefix_length (n v Q q:ℕ) (fit:q≤Q):
    CompactRank.count (Ordinal.flat (sectionSize n v Q) (slotsAt n v)) (q*sectionSize n v Q)=before n v q:=by
  let span:=sectionSize n v Q
  induction q with
  | zero=>simp [CompactRank.count,before]
  | succ q ih=>
    have cap:sectionSize n v q≤span:=section_mono n v (by omega)
    rw [Nat.succ_mul,prefix_cells span (slotsAt n v) q span le_rfl,ih (by omega),counted_row,min_eq_right cap,before]

def body (n v:ℕ) (c:ℕ→ℕ→ℕ) (q:ℕ):List Bool:=NativeMoment.indexFile n (1+v*(q-2)) (c q)
def gathered (n v:ℕ) (c:ℕ→ℕ→ℕ) (Q:ℕ):List Bool:=
  (List.range Q).flatMap (fun q=>if odd q then Scratch.Map.record (body n v c q) else [])

theorem gathered_length (n v:ℕ) (c:ℕ→ℕ→ℕ) (Q:ℕ):(gathered n v c Q).length=before n v Q:=by
  induction Q with
  | zero=>rfl
  | succ q ih=>
    rw [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,←gathered,ih,before]
    cases flag:odd q <;>simp [Scratch.Map.record,Scratch.Map.pairs_size,body,NativeMoment.index_length,sectionSize,Nat.mul_comm]

theorem actual_records (B n v:ℕ) (c:ℕ→ℕ→ℕ):
    gathered n v c (NativeD2ReplySource.count B)=Scratch.Map.media (body n v c) (primes B):=by
  unfold gathered;rw [include_records]
  simp only [Scratch.Map.media,Scratch.Map.records,List.flatMap_map]
  rfl

theorem uniform_room (n v Q:ℕ) (c:ℕ→ℕ→ℕ):(gathered n v c Q).length≤Q*sectionSize n v Q:=by
  rw [gathered_length,←prefix_length n v Q Q le_rfl];exact Ordinal.bound .. 

end Paper7.CircuitBlocks.Boundary.Monomial.Batch
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.prefix_length
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.Batch.actual_records

