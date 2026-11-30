import Paper7.NormalBarrierTracePhysicalProductSize
import Paper7.NormalBarrierTracePhysicalComposition
/-! Compute the exact minimum power of two from the source rank and width.
The factor 2^r−1 is r occupied one bits, never an exponential unary field.
The ordinary running time of the size selection is polynomial in r+w. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
def target (r w:ℕ):=(2^r-1)*(2*(w-1))
def hidden (r w:ℕ):=max r (target r w).size
theorem exact (r w j:ℕ):hidden r w≤j↔2^r≤(2:ℕ)^j ∧ 2*((2^r-1)*(w-1))<2^j:=by
  rw [hidden,max_le_iff,Nat.size_le]
  have pow_:r≤j↔(2:ℕ)^r≤2^j:=⟨Nat.pow_le_pow_right (by decide),fun h=>by
    by_contra! lt;exact (Nat.not_lt_of_ge h) (Nat.pow_lt_pow_right (by decide) lt)⟩
  rw [pow_];unfold target;ring_nf
theorem power_size (x:ℕ):2^x.size≤2*(x+1):=by
  cases e:x.size with
  | zero=>rw [pow_zero];omega
  | succ n=>
    have h:n<x.size:=e.symm ▸ Nat.lt_succ_self n
    have lo:2^n≤x:=Nat.lt_size.mp h
    rw [pow_succ];omega
theorem field_bound (r w:ℕ):2^(hidden r w)≤4*(w+1)*2^r:=by
  have scale:(2:ℕ)^r≤4*(w+1)*2^r:=Nat.le_mul_of_pos_left _ (by positivity)
  have prod_:target r w≤(2^r)*(2*w):=Nat.mul_le_mul (Nat.sub_le ..) (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have pos:0<(2:ℕ)^r:=by positivity
  have t:=power_size (target r w)
  have v:2^(target r w).size≤4*(w+1)*2^r:=by
    apply t.trans;calc
      2*(target r w+1)≤2*((2^r)*(2*w)+1):=Nat.mul_le_mul_left _ (Nat.succ_le_succ prod_)
      _≤4*(w+1)*2^r:=by nlinarith only [pos]
  by_cases h:r≤(target r w).size
  · simpa [hidden,max_eq_right h] using v
  · simpa [hidden,max_eq_left (le_of_not_ge h)] using scale

theorem combine {α:Type} (s:α→Word) (a b:α→ℕ) (x:Prints s (fun i=>tally (a i))) (y:Prints s (fun i=>tally (b i))) (T:Term 2):
    Prints s (fun i=>tally (T.eval (![a i,b i]))) :=by
  apply Files.term s (by decide:2≤252) (fun i=>![a i,b i]) _ T
  intro i;fin_cases i <;>first|exact x|exact y
theorem maximum {α:Type} (s:α→Word) (a b:α→ℕ) (x:Prints s (fun i=>tally (a i))) (y:Prints s (fun i=>tally (b i))):
    Prints s (fun i=>tally (max (a i) (b i))):=by
  let t:Term 2:=(Term.var 0).plus ((Term.var 1).minus (.var 0))
  apply (combine s a b x y t).congr;intro i;apply congrArg tally;change a i+(b i-a i)=max (a i) (b i);omega

theorem degree_file {α:Type} (s:α→Word) (r w:α→ℕ) (rank:Prints s (fun x=>tally (r x)))
    (width:Prints s (fun x=>tally (w x))):Prints s (fun x=>tally (hidden (r x) (w x))):=by
  let pad:=fun x=>w x+3;let B:=fun x=>r x+pad x;let Y:=fun x=>2*(w x-1)
  have room:Prints s (fun x=>tally (B x)):=rank.append (width.successor.successor.successor) |>.congr
    (fun x=>by simp [tally,B,pad,List.replicate_add])
  have a:Prints s (fun x=>mask (B x) (2^r x-1)):=(rank.append (Slice.zeros width.successor.successor.successor)).congr
    (fun x=>by rw [mask,NativeBinary.low_zero];exact (all_ones (r x) (pad x)).symm)
  have yy:Prints s (fun x=>tally (Y x)):=by
    let t:Term 2:=(Term.constant 2).times ((Term.var 1).minus (.constant 1))
    apply (combine s r w rank width t).congr;intro x;apply congrArg tally
    change ((Term.constant 2).times ((Term.var 1).minus (.constant 1))).eval (![r x,w x])=_
    rw [Term.times_value];rfl
  have within (x:α):Y x<2^(pad x):=by
    have h:w x<2^w x:=Nat.lt_two_pow_self
    change 2*(w x-1)<2^(w x+3)
    rw [pow_add];norm_num;omega
  have cap (x:α):Y x<2^B x:=(within x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  have y:=numeric s B Y cap room yy
  have value_:=multiply s B (fun x=>2^r x-1) Y cap a y
  have fit (x:α):target (r x) (w x)<2^B x:=by
    change (2^r x-1)*Y x<2^(r x+pad x)
    rw [pow_add]
    have p:0<(2:ℕ)^r x:=by positivity
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.sub_le ..) (within x) p
  have bits:=significant s B (fun x=>target (r x) (w x)) fit value_
  exact maximum s r (fun x=>(target (r x) (w x)).size) rank bits
end Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize.degree_file
#print axioms Paper7.NormalBarrier.BinaryModulus.Physical.FieldSize.exact

