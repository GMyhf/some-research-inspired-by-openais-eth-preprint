import Paper7.CircuitEncodingFile
import Paper7.ReductionLanguageModel

/-! Self-delimiting natural fields used in the raw-language queries.
The header and payload are actual finite bit lists with a real parser. -/

namespace Paper7.CircuitLanguages.Fields
open CircuitEncoding.Code ReductionLanguages

def width (v : ℕ) := v.log2+1
def unary (v : ℕ) := List.replicate v true++[false]
def natField (v : ℕ) := unary (width v)++field (width v) v

def readNat (s : List Bool) : Option (ℕ×List Bool) := do
  let (k,u) ← readUnary s
  readNumber k u

theorem width_pos (v : ℕ) : v<2^width v := by
  simpa only [width,Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1<2) v

theorem read_unary (d : ℕ) (s : List Bool) : readUnary (unary d++s)=some (d,s) := by
  simpa [unary,List.append_assoc] using unary_ok d s

theorem read_field (d : ℕ) (s : List Bool) : readNat (natField d++s)=some (d,s) := by
  rw [natField,List.append_assoc,readNat,read_unary]
  exact CircuitEncoding.Code.read_field _ _ (width_pos d) s

theorem field_size (d : ℕ) : (natField d).length=2*width d+1 := by
  simp [natField,unary,field_length]
  omega

def bits (x : Input) : List Bool := List.ofFn x.2
def word (b : List Bool) : Input := ⟨b.length,b.get⟩

theorem bits_word (b : List Bool) : bits (word b)=b := by simp [bits,word]
theorem word_bits (x : Input) : word (bits x)=x := List.equivSigmaTuple.apply_symm_apply x

end Paper7.CircuitLanguages.Fields
#print axioms Paper7.CircuitLanguages.Fields.read_field
