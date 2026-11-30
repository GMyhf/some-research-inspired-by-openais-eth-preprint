import Paper7.CircuitOracleCompactCarry
import Paper7.CircuitOracleCompactWordFlags
import Paper7.FinitePrecisionUniversalBits

namespace Paper7.CircuitLanguages.Relativized.CompactNumbers
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Preparation.ResidueDigits
open CompactWords

/-- A physical bit reader for an original strided field or an existing public little-endian numeral. -/
inductive Reader (k : ℕ) where
  | field (start width : Term k)
  | numeral (value base : Term k)
def Reader.up : Reader k→Reader (k+1)
  | .field p B=>.field p.up B.up
  | .numeral q t=>.numeral q.up t.up
def Reader.bit (s : Reader k) (j : Term k):Formula k:=match s with
  | .field p B=>readLane (p.plus ((B.minus (.constant 1)).minus j)) 2
  | .numeral q t=>label q t j
def Reader.see (s : Reader k) (v : Fin k→ℕ) (m : ℤ→Bool) (j : ℕ):Bool:=match s with
  | .field p B=>lane m (p.eval v+(B.eval v-1-j)) 2
  | .numeral q t=>if q.eval v=0 then false else m (t.eval v+j:ℕ)
theorem Reader.read (s : Reader k) (j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (s.bit j).value v m=s.see v m (j.eval v):=by
  cases s with
  | field p B=>rw [Reader.bit,CompactWords.read];rfl
  | numeral q t=>
    rw [Reader.bit,label,UniformTableau.branch_value]
    by_cases z:q.eval v=0
    · rw [if_pos (by exact z)];simp only [Reader.see,z,if_pos];rfl
    · rw [if_neg (by exact z),UniformTableau.bit_value];simp only [Reader.see,z,if_false];rfl
theorem Reader.lifted (s : Reader k) (v : Fin k→ℕ) (m : ℤ→Bool) (h j : ℕ):
    s.up.see (extend v h) m j=s.see v m j:=by cases s <;>simp only [Reader.up,Reader.see,Term.lifted]

def Reader.Fits (s : Reader k) (v : Fin k→ℕ) (D K : ℕ):Prop:=match s with
  | .field p B=>(p.eval v+B.eval v+1)*3+2≤K
  | .numeral _ t=>t.eval v+D≤K
theorem Reader.lift_fits (s : Reader k) (v : Fin k→ℕ) (h D K : ℕ):s.up.Fits (extend v h) D K↔s.Fits v D K:=by
  cases s <;>simp only [Reader.up,Reader.Fits,Term.lifted]
theorem Reader.protected (s : Reader k) (j : Term k) (v : Fin k→ℕ) (D K : ℕ) (safe:s.Fits v D K) (idx:j.eval v<D):
    (s.bit j).safe v K:=by
  cases s with
  | field p B=>
    apply read_safe;change (p.eval v+(B.eval v-1-j.eval v))*3+2<K
    change (p.eval v+B.eval v+1)*3+2≤K at safe;omega
  | numeral q t=>apply label_safe;change t.eval v+D≤K at safe;omega

theorem field_value (p B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (j : ℕ) (bound:j<B.eval v):
    (Reader.field p B).see v m j=(num m (p.eval v) (B.eval v)).testBit j:=by
  let n:=B.eval v
  let x:=digits m (p.eval v) n
  let b:=FiniteThreshold.number x
  let i:Fin n:=⟨n-1-j,by change j<n at bound;omega⟩
  have room:b<2^n:=FiniteThreshold.number_lt _
  have eq:x=FiniteThreshold.digits n b:=FiniteThreshold.number_injective n (FiniteThreshold.number_digits n b room).symm
  have one:=congrFun eq i
  rw [UniversalGenerator.digits_bit n b room i] at one
  have col:n-1-i.val=j:=by dsimp [i];change j<n at bound;omega
  rw [col] at one;exact one

end Paper7.CircuitLanguages.Relativized.CompactNumbers
#print axioms Paper7.CircuitLanguages.Relativized.CompactNumbers.field_value

