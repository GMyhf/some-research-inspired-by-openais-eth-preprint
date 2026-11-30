import Paper7.CircuitOracleAddress
import Paper7.ReductionCountingModel

/-! A count-bit request has a real parsed binary index and a complete
original input word, including its trailing zeroes. -/
namespace Paper7.CircuitLanguages.Relativized.CountBits
open ReductionLanguages

def address (x : Input) (j : ℕ) : Word :=
  true::header (Fields.natField j++Fields.bits x)

def decode : Word→Option (ℕ×Input)
  | []=>none
  | false::_=>none
  | true::s=>do
    let (p,tail)←splitHeader s
    if tail≠[] then none else
      let (j,x)←Fields.readNat p
      return (j,Fields.word x)

def oracle (f : Input→ℕ) (s : Word) : Bool :=
  match decode s with | none=>false | some (j,x)=>(f x).testBit j

theorem decoded (x : Input) (j : ℕ) : decode (address x j)=some (j,x):=by
  have split_:=split_header (Fields.natField j++Fields.bits x) []
  rw [List.append_nil] at split_
  simp [address,decode,split_,Fields.read_field,Fields.word_bits]

theorem answered (f : Input→ℕ) (x : Input) (j : ℕ) :
    oracle f (address x j)=(f x).testBit j:=by rw [oracle,decoded]

theorem length (x : Input) (j : ℕ) :
    (address x j).length=2*x.1+4*Fields.width j+4:=by
  simp only [address,List.length_cons,header_size,List.length_append,Fields.field_size,
    Fields.bits,List.length_ofFn]
  omega

theorem paths_bound (V : Verifier) (c d : ℕ) (x : Input) :
    paths V c d x≤2^(c*(x.1+1)^d):=by
  classical
  exact (Nat.card_le_card_of_injective
    (Subtype.val : {y : Fin (c*(x.1+1)^d)→Bool // Accepts V.decider (pair x y)}→_)
    Subtype.val_injective).trans_eq (by simp)

theorem sharp_bound (f : Input→ℕ) (sharp : SharpP f):
    ∃k : ℕ,∀x : Input,f x<2^((x.1+2)^k+1):=by
  obtain ⟨V,c,d,same⟩:=sharp
  refine ⟨c+d,?_⟩
  intro x
  have coefficient : c≤(x.1+2)^c:=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c)
  have argument : (x.1+1)^d≤(x.1+2)^d:=Nat.pow_le_pow_left (by omega) d
  have power : c*(x.1+1)^d≤(x.1+2)^(c+d):=by
    rw [pow_add];exact Nat.mul_le_mul coefficient argument
  rw [same]
  exact (paths_bound V c d x).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))

#print axioms answered
#print axioms sharp_bound
end Paper7.CircuitLanguages.Relativized.CountBits
