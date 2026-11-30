import Paper7.NativeRadixDigits
import Paper7.NativeBinaryGeometrySplit

namespace Paper7.NativeSignedRadix
open NativeBinary NativeComplexity.IntegerWeightCode FinitePrecision

def natEval (base:ℕ):List ℕ→ℕ
  | []=>0
  | x::xs=>x+base*natEval base xs

theorem natEval_cast (base:ℕ) (xs:List ℕ):
    (natEval base xs:ℤ)=evalDigits (base:ℤ) (List.map (fun (x:ℕ)=>(x:ℤ)) xs):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [natEval,Nat.cast_add,Nat.cast_mul,List.map_cons,evalDigits,ih]

theorem low_packed (b:ℕ) (xs:List ℕ) (small:∀x∈xs,x<2^b):
    BitStream.low (b*xs.length) (natEval (2^b) xs) []=xs.flatMap (fun x=>BitStream.low b x []):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have head:=small x (by simp)
    have tail_:=ih (fun a ha=>small a (List.mem_cons_of_mem x ha))
    simp only [List.length_cons,natEval,List.flatMap_cons]
    rw [Nat.mul_succ,Nat.add_comm (b*xs.length) b,NativeBinaryGeometrySplit.low_split]
    have rem:(x+2^b*natEval (2^b) xs)%2^b=x:=by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt head]
    have quot:(x+2^b*natEval (2^b) xs)/2^b=natEval (2^b) xs:=by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),Nat.div_eq_of_lt head,Nat.zero_add]
    rw [quot,tail_]
    congr 1
    rw [←low_mod,rem]

def offset (k:ℕ) (x:ℤ):ℕ:=(x+(2^k:ℕ)).toNat
def bias (k N:ℕ):ℤ:=evalDigits ((2^(k+1):ℕ):ℤ) (List.replicate N ((2^k:ℕ):ℤ))

theorem offset_exact (k:ℕ) (x:ℤ) (bound:x.natAbs<2^k):
    (offset k x:ℤ)=x+(2^k:ℕ) ∧ offset k x<2^(k+1):=by
  have ab:|x|<((2^k:ℕ):ℤ):=by rw [Int.abs_eq_natAbs];exact_mod_cast bound
  have both:=abs_lt.mp ab
  have positive:0≤x+((2^k:ℕ):ℤ):=by omega
  have one:(offset k x:ℤ)=x+(2^k:ℕ):=Int.toNat_of_nonneg positive
  refine ⟨one,?_⟩
  have pow:((2^(k+1):ℕ):ℤ)=((2^k:ℕ):ℤ)+((2^k:ℕ):ℤ):=by rw [pow_succ];push_cast;ring
  have upper:(offset k x:ℤ)<((2^(k+1):ℕ):ℤ):=by rw [one,pow];omega
  exact_mod_cast upper

theorem offset_sum (k:ℕ) (xs:List ℤ) (bounds:∀x∈xs,x.natAbs<2^k):
    evalDigits ((2^(k+1):ℕ):ℤ) xs+bias k xs.length=
      (natEval (2^(k+1)) (xs.map (offset k)):ℤ):=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have head:=(offset_exact k x (bounds x (by simp))).1
    have rest:=ih (fun a ha=>bounds a (List.mem_cons_of_mem x ha))
    simp only [evalDigits,bias,List.length_cons,List.replicate_succ,List.map_cons,natEval,Nat.cast_add,Nat.cast_mul]
    rw [head]
    dsimp only [bias] at rest
    rw [←rest]
    ring

theorem biased_word (k:ℕ) (xs:List ℤ) (bounds:∀x∈xs,x.natAbs<2^k):
    encode ((k+1)*xs.length)
      ((evalDigits ((2^(k+1):ℕ):ℤ) xs:Word ((k+1)*xs.length))+(bias k xs.length:Word ((k+1)*xs.length)))=
      (xs.map (offset k)).flatMap (fun x=>BitStream.low (k+1) x []):=by
  rw [←Int.cast_add,offset_sum k xs bounds,Int.cast_natCast,encode_cast]
  convert low_packed (k+1) (xs.map (offset k)) ?_ using 1
  · simp only [List.length_map]
  · intro x hx
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
    exact (offset_exact k y (bounds y hy)).2

theorem bias_word (k N:ℕ):
    encode ((k+1)*N) (bias k N:Word ((k+1)*N))=
      (List.replicate N (2^k)).flatMap (fun x=>BitStream.low (k+1) x []):=by
  have same:bias k N=(natEval (2^(k+1)) (List.replicate N (2^k)):ℤ):=by
    rw [natEval_cast,List.map_replicate,bias]
  rw [same,Int.cast_natCast,encode_cast]
  convert low_packed (k+1) (List.replicate N (2^k)) ?_ using 1
  · simp only [List.length_replicate]
  · intro x hx
    have eq:x=2^k:=(List.mem_replicate.mp hx).2
    rw [eq]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)

end Paper7.NativeSignedRadix
#print axioms Paper7.NativeSignedRadix.biased_word
#print axioms Paper7.NativeSignedRadix.bias_word
