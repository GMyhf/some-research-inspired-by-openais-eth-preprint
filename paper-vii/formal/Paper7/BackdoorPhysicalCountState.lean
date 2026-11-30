import Paper7.BackdoorPhysicalLeafEnumeration
import Paper7.BackdoorPhysicalLeafPairHeader
import Paper7.NativeBinaryWords

namespace Paper7.QuadraticVerifier.BackdoorCount.Branches.State
open Explicit Explicit.Scan CircuitBlocks.Boundary CircuitBlocks.Boundary.BlockEntry CircuitBlocks.Boundary.Source
open NativeBinary CircuitLanguages CircuitLanguages.Preparation CountCompiler.GateCNF
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def equations (L:BackdoorCount.Input n r):List Bool:=
  let s:=(occurrences L).length;Explicit.Original.matrix s r (Explicit.Original.owner L)++Explicit.Original.matrix s n (Data.incidence L)
def payload (L:BackdoorCount.Input n r) (B:Support n) (j value:ℕ):List Bool:=
  Explicit.Original.allowed B++(BitStream.low (n+1) j []++(BitStream.low (n+1) value []++equations L))
def file (L:BackdoorCount.Input n r) (B:Support n) (j value:ℕ):ReductionLanguages.Input:=
  RawFamily.binarySource (by decide:3≤252) ![n,r,(occurrences L).length] (payload L B j value)
def wide (N:Term k):Term k:=N.plus (.constant 1)
def sumAt (N:Term k):Term k:=N.plus (wide N)
def dataAt (N:Term k):Term k:=(sumAt N).plus (wide N)
def area (N R S:Term k):Term k:=(S.times R).plus (S.times N)
def size (N R S:Term k):Term k:=(dataAt N).plus (area N R S)
def high (N R S:Term k):Term k:=endRank (size N R S) N
def book (N R S:Term k):Family k:=rankBook (.constant 0) (size N R S) N

theorem eq_size (L:BackdoorCount.Input n r):(equations L).length=(occurrences L).length*r+(occurrences L).length*n:=by
  simp only [equations,List.length_append,Explicit.Original.matrix_length]
theorem size_ (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ) (N R S:Term k) (v:Fin k→ℕ)
    (nv:N.eval v=n) (rv:R.eval v=r) (sv:S.eval v=(occurrences L).length):
    (size N R S).eval v=(payload L B j val).length:=by
  simp only [payload,Explicit.Original.allowed,List.length_append,List.length_ofFn,BitStream.low_length,List.length_nil,Nat.add_zero,eq_size]
  change N.eval v+(N.eval v+1)+(N.eval v+1)+((S.times R).eval v+(S.times N).eval v)=_
  rw [Term.times_value,Term.times_value,nv,rv,sv];omega

structure Data (m:ℤ→Bool) (L:BackdoorCount.Input n r) (B:Support n) (j val:ℕ):Prop where
  mask:Line m 0 n (memAt B)
  number:view m n (n+1)=BitStream.low (n+1) j []
  total:view m (n+(n+1)) (n+1)=BitStream.low (n+1) val []
  bits:view m (n+(n+1)+(n+1)) (equations L).length=equations L

theorem read_ (L:BackdoorCount.Input n r) (B:Support n) (j value:ℕ) (extra:List Bool):
    Data (memory (payload L B j value++extra)) L B j value:=by
  let h:=n+1;let xs:=payload L B j value++extra
  let bs:=Explicit.Original.allowed B;let num:=BitStream.low h j [];let acc:=BitStream.low h value [];let eqs:=equations L
  have u:bs.length=n:=List.length_ofFn
  have one:num.length=h:=by simp [num,BitStream.low_length]
  have two:acc.length=h:=by simp [acc,BitStream.low_length]
  have whole:Segment xs 0 (bs++(num++(acc++eqs))):=⟨[],extra,rfl,rfl⟩
  have nums:=segment_right whole;rw [u,Nat.zero_add] at nums
  have vals:=segment_right nums;rw [one] at vals
  have data_:=segment_right vals;rw [two] at data_
  refine ⟨LeafSource.Original.flag B xs 0 (segment_left whole),?_,?_,PairAppend.segment_view data_⟩
  · have v:=PairAppend.segment_view (segment_left nums);rw [one] at v;exact v
  · have v:=PairAppend.segment_view (segment_left vals);rw [two] at v;exact v

theorem rank (N R S:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (L:BackdoorCount.Input n r) (B:Support n) (j value:ℕ)
    (raw:Data m L B j value) (nv:N.eval v=n):
    let out:=rows 0 m ((book N R S).rows v);let a:=(size N R S).eval v
    RankBoard out a n (memAt B) ∧ agree a out m:=by
  have N_:(0:ℕ)+N.eval v≤(size N R S).eval v:=by change 0+N.eval v≤N.eval v+(N.eval v+1)+(N.eval v+1)+(area N R S).eval v;omega
  have val:=rank_written (.constant 0) (size N R S) N v m (memAt B) (by simpa only [nv] using raw.mask) N_
  simpa only [nv] using val

end Paper7.QuadraticVerifier.BackdoorCount.Branches.State
#print axioms Paper7.QuadraticVerifier.BackdoorCount.Branches.State.rank

