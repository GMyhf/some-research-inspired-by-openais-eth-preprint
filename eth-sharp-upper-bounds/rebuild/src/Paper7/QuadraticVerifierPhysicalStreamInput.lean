import Paper7.QuadraticVerifierPhysicalStreamLayout
import Paper7.NativeBinaryMemory

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter
open FinitePrecision

def file (qs : List (Poly n)):List Bool:=false::raw qs
def memory (qs : List (Poly n)):=NativeBinary.memory (file qs)

theorem length_raw (qs : List (Poly n)):(raw qs).length=qs.length*polyCells n:=by
  induction qs with
  | nil=>simp [raw]
  | cons q qs ih=>
    change (Tape.encode q++raw qs).length=(qs.length+1)*polyCells n
    rw [List.length_append,Tape.encode_length,ih,Nat.succ_mul,Nat.add_comm]

theorem length_file (qs : List (Poly n)):(file qs).length=masks n qs.length:=by simp [file,masks,length_raw,Nat.add_comm]

theorem tail_cell (xs : List Bool) (j : ℕ):NativeBinary.memory (false::xs) (1+j:ℕ)=NativeBinary.memory xs j:=by
  simp [NativeBinary.memory,Streaming.sym,Nat.one_add,show ¬ (j:ℤ)<0 by omega,show ¬ (j:ℤ)+1<0 by omega]

theorem clear_flag (qs : List (Poly n)):memory qs 0=false:=by simp [memory,file,NativeBinary.memory,Streaming.sym]
theorem blank (qs : List (Poly n)) (j : ℕ) (after:masks n qs.length≤j):memory qs j=false:=by
  apply NativeBinary.memory_blank;right;rw [length_file];exact_mod_cast after

theorem initial (qs : List (Poly n)):State (memory qs) qs 0:=by
  let r:=qs.length;let a:=acc n r;let W:=width n r;let ms:=masks n r
  have lo:ms+r=a:=rfl
  refine ⟨?_,?_,?_⟩
  · intro i j hj
    have cap:=Nat.mul_le_mul_right (polyCells n) (Nat.succ_le_of_lt i.isLt);rw [Nat.succ_mul] at cap
    have less:1+i.val*polyCells n+j<ms:=by dsimp [ms,masks,r];omega
    refine ⟨by change _<a+W;omega,?_⟩
    change NativeBinary.memory (false::raw qs) (1+i.val*polyCells n+j:ℕ)=_
    rw [Nat.add_assoc,tail_cell]
    simpa only [entry,List.getElem?_eq_getElem i.isLt,Option.getD_some] using original_bit qs i.val i.isLt j hj
  · intro i
    have inside:=i.isLt;change ms+i.val<a+W ∧ _
    refine ⟨by omega,?_⟩
    rw [blank qs _ (Nat.le_add_right ..),character_bit];simp
  · have zero:partialSum qs.get 0=0:=by simp [partialSum]
    rw [zero,Int.cast_zero]
    have expected:=NativeBinary.encode_cast (width n r) 0
    simp only [Nat.cast_zero] at expected
    rw [expected];apply (bit_view ..).mpr;intro i
    change memory qs (a+i.val:ℕ)=_
    rw [blank qs _ (by change ms≤a+i.val;omega)];simp

theorem answer_bits (qs : List (Poly n)) (m : ℤ→Bool) (state:State m qs (2^qs.length)):
    NativeBinary.view m (acc n qs.length+qs.length) (n+1)=BitStream.low (n+1) (zeros qs.get).card []:=by
  let r:=qs.length;let a:=acc n r;let W:=width n r;let num:ℕ:=2^r*(zeros qs.get).card
  have eq_:partialSum qs.get (2^qs.length)=(num:ℤ):=by rw [complete_sum];simp only [num,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,r]
  have total:=state.total;rw [eq_,Int.cast_natCast,NativeBinary.encode_cast] at total
  apply (bit_view ..).mpr;intro i
  let idx:Fin W:=⟨r+i.val,by have fit:=i.isLt;dsimp [W,width];omega⟩
  have cell: m (a+idx.val:ℕ)=num.testBit idx.val:=(bit_view ..).mp total idx
  have shifts:num.testBit (r+i.val)=(zeros qs.get).card.testBit i.val:=by
    have h:=Nat.testBit_two_pow_mul_add (zeros qs.get).card (b:=0) (i:=r) (by positivity) (r+i.val)
    simpa only [num,Nat.add_zero,if_neg (by omega : ¬r+i.val<r),Nat.add_sub_cancel_left] using h
  change m (a+r+i.val:ℕ)=_;rw [Nat.add_assoc];exact cell.trans shifts

theorem count_width (qs : List (Poly n)):(zeros qs.get).card<2^(n+1):=by
  have h:=Finset.card_le_univ (zeros qs.get);simp [X] at h
  have positive:0<2^n:=by positivity
  rw [pow_succ];omega

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream.initial
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream.answer_bits

