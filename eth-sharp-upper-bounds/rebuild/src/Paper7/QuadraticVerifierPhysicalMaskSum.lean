import Paper7.QuadraticVerifierRankStream
import Paper7.QuadraticVerifierPhysicalWalshWeight
import Paper7.WordSimulationPrimitives

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
open scoped BigOperators

def character (r j : ℕ):X r:=fun i=>if j.testBit i.val then 1 else 0
theorem character_bit (r j : ℕ) (i : Fin r):Tape.bit (character r j i)=j.testBit i.val:=by
  unfold character;cases j.testBit i.val <;>rfl

def enumerate (r : ℕ):Fin (2^r)≃X r where
  toFun j:=character r j.val
  invFun x:=(WordSimulation.bitWord (fun i=>Tape.bit (x i))).toFin
  left_inv j:=by
    have data:(fun i=>Tape.bit (character r j.val i))=WordSimulation.bits (BitVec.ofFin j):=by
      funext i;rw [character_bit];rfl
    change (WordSimulation.bitWord (fun i=>Tape.bit (character r j.val i))).toFin=j
    rw [data,WordSimulation.bitWord_bits,BitVec.toFin_ofFin]
  right_inv x:=by
    funext i
    have read:(WordSimulation.bitWord (fun i=>Tape.bit (x i))).toFin.val.testBit i.val=Tape.bit (x i):=WordSimulation.bitWord_digit _ _
    simp only [character,read];rcases field_zero_or_one (x i) with z|z <;>rw [z] <;>rfl

def item (qs : Fin r→Poly n) (j : ℕ):ℤ:=gap (weighted qs (character r j))
def partialSum (qs : Fin r→Poly n) (p : ℕ):ℤ:=∑j∈Finset.range p,item qs j

theorem sum_next (qs : Fin r→Poly n) (p : ℕ):partialSum qs (p+1)=partialSum qs p+item qs p:=Finset.sum_range_succ _ _

theorem partial_bound (qs : Fin r→Poly n) (p : ℕ):|partialSum qs p|≤p*(2:ℤ)^n:=by
  calc
    _≤∑j∈Finset.range p,|item qs j|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_j∈Finset.range p,(2:ℤ)^n:=Finset.sum_le_sum fun j _=>gap_abs_le _
    _=_:=by simp

theorem complete_sum (qs : Fin r→Poly n):partialSum qs (2^r)=(2:ℤ)^r*(zeros qs).card:=by
  calc
    _=∑j : Fin (2^r),item qs j.val:=(Fin.sum_univ_eq_sum_range (item qs) _).symm
    _=∑x : X r,gap (weighted qs x):=(enumerate r).sum_comp (fun x=>gap (weighted qs x))
    _=characterSum qs:=by simp only [characterSum,solve_correct]
    _=_:=characterSum_exact qs

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.complete_sum

