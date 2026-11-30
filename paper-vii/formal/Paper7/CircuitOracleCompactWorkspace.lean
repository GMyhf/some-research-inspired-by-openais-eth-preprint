import Paper7.CircuitOracleCompactParameters

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat CompactWords
open Preparation.ResidueDigits PermissionUniversalPascal
def flags (N : Term k):=(inc N).times (.constant 8)
def ranks (N : Term k):=(flags N).plus N
def endRanks (N : Term k):=(ranks N).plus ((inc N).times (inc N))
def width (N : Term k):=(inc N).times (.constant 4)
def publicAt (N q : Term k):=place (width N) q (endRanks N)
def endPublic (N : Term k):=limit (width N) (inc (width N)) (endRanks N)
def publicWord (N q : Term k):CompactNumbers.Reader k:=.numeral q (publicAt N q)
def program (N : Term k):Family k:=
  .seq (autoPipeline N (flags N) (ranks N) (endRanks N)) (code (width N) (inc (width N)) (endRanks N))

def flagBase (n : ℕ):=(n+1)*8
def rankBase (n : ℕ):=flagBase n+n
def rankEnd (n : ℕ):=rankBase n+(n+1)*(n+1)
def bits (n : ℕ):=(n+1)*4
def place_ (n q : ℕ):=rankEnd n+1+PermissionUniversalPascal.addr (bits n) 1 (q-1) 1
def end_ (n : ℕ):=rankEnd n+1+PermissionUniversalPascal.scratch (bits n) 1 (bits n)

theorem layout (N : Term k) (v : Fin k→ℕ):
    (flags N).eval v=flagBase (N.eval v) ∧ (ranks N).eval v=rankBase (N.eval v) ∧
    (endRanks N).eval v=rankEnd (N.eval v) ∧ (width N).eval v=bits (N.eval v) ∧ (endPublic N).eval v=end_ (N.eval v):=by
  simp only [flags,ranks,endRanks,width,endPublic,limit,Term.plus,Term.times_value,Term.eval,Bin.eval,inc_eval,
    PermissionUniversalPascal.address_eval,pos,pred,Term.minus,Nat.add_sub_cancel,flagBase,rankBase,rankEnd,bits,end_,PermissionUniversalPascal.scratch,and_self]
theorem place_eval (N q : Term k) (v : Fin k→ℕ):(publicAt N q).eval v=place_ (N.eval v) (q.eval v):=by
  rw [publicAt,place,show ((inc (endRanks N)).plus (PermissionUniversalPascal.address (width N) (.constant 1) (pred q) (.constant 1))).eval v=
    (inc (endRanks N)).eval v+(PermissionUniversalPascal.address (width N) (.constant 1) (pred q) (.constant 1)).eval v by rfl,
    inc_eval,PermissionUniversalPascal.address_eval,(layout N v).2.2.1,(layout N v).2.2.2.1];rfl

structure Ready (raw m : ℤ→Bool) (n B : ℕ):Prop where
  prefix_ : ∀i<flagBase n,m i=raw i
  first_ : ∀i<n,m (flagBase n+i:ℕ)=flag raw B i
  prefixRanks : ∀t≤n,∀j≤n,m (Cuboid.index (rankBase n) 1 (n+1) t 0 j)=decide (CompactRank.count (flag raw B) t=j)
  numbers : ∀q≤bits n+1,∀j≤bits n,q≠0→m (place_ n q+j:ℕ)=q.testBit j

theorem prepared (N : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (B : ℕ) (typed:FirstZero raw B) (bn:B≤N.eval v):
    Ready raw (rows 0 raw ((program N).rows v)) (N.eval v) B:=by
  let n:=N.eval v
  let tmp:=endRanks N
  let prior:=rows 0 raw ((autoPipeline N (flags N) (ranks N) tmp).rows v)
  obtain ⟨ff,rr,tt,ww,_⟩:=layout N v
  have at_:=autoRank N (flags N) (ranks N) tmp v raw B typed bn (by rw [ff];unfold flagBase;omega)
    (by rw [ff];unfold flagBase;omega) (by rw [ff,rr];rfl) (by change _≤(endRanks N).eval v;rw [rr,tt];simp [totalCells,rankEnd])
  obtain ⟨src,fs,rs⟩:=at_
  have values:=CompactNumbers.table (width N) (width N) tmp v prior
  let final_:=rows 0 prior ((code (width N) (inc (width N)) tmp).rows v)
  have keep (j : ℕ) (small:j≤rankEnd n):final_ j=prior j:=values.2 j (by change _≤(endRanks N).eval v;rw [tt];exact small)
  simp only [program,Family.rows,rows_append]
  change Ready raw final_ n B
  constructor
  · intro i hi;rw [keep i (by dsimp [rankEnd,rankBase];omega)];apply src;rw [ff];exact hi
  · intro i hi
    rw [keep _ (by dsimp [rankEnd,rankBase];omega),←ff];exact fs i hi
  · intro t ht j hj
    have small:Cuboid.index (rankBase n) 1 (n+1) t 0 j≤rankEnd n:=by
      have le:=Nat.mul_le_mul_right (n+1) (show t+1≤n+1 by omega)
      simp only [Cuboid.index,rankEnd,Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.add_mul] at le ⊢;omega
    rw [keep _ small,←rr];exact rs t ht j hj
  · intro q hq j hj nz
    have avail:=values.1 (.constant q) (by change q≤(width N).eval v+1;rw [ww];exact hq) ⟨j,by rw [ww];exact Nat.lt_succ_of_le hj⟩ nz
    have addr_:=place_eval N (.constant q) v
    change (place (width N) (.constant q) tmp).eval v=place_ n q at addr_
    change final_ ((place (width N) (.constant q) tmp).eval v+j:ℕ)=q.testBit j at avail
    rwa [addr_] at avail

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.prepared





