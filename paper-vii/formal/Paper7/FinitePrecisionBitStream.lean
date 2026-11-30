import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Prefix binary streams with executable decoders. All writers take an
existing suffix, so composing fields never copies the suffix. -/

namespace Paper7.BitStream

abbrev Tape := List Bool

structure Codec (X : Type) where
  put : X → Tape → Tape
  parse : Tape → Option (X × Tape)
  size : X → ℕ
  parse_put : ∀ x tail, parse (put x tail) = some (x,tail)
  length_put : ∀ x tail, (put x tail).length = size x + tail.length

namespace Codec
variable {X Y : Type}
def bits (c : Codec X) (x : X) := c.put x []

theorem parse_bits (c : Codec X) (x : X) : c.parse (c.bits x)=some (x,[]) := c.parse_put x []
theorem bit_length (c : Codec X) (x : X) : (c.bits x).length=c.size x := by
  simpa [bits] using c.length_put x []

def flag : Codec Bool where
  put := List.cons
  parse := fun | []=>none | b::rest=>some (b,rest)
  size := fun _=>1
  parse_put := by intros; rfl
  length_put := by intros; simp [Nat.add_comm]

def via (c : Codec Y) (e : X ≃ Y) : Codec X where
  put := fun x=>c.put (e x)
  parse := fun xs=>do
    let (y,tail) ← c.parse xs
    return (e.symm y,tail)
  size := fun x=>c.size (e x)
  parse_put := by intro x tail; simp [c.parse_put]
  length_put := fun x=>c.length_put (e x)

def pair (a : Codec X) (b : Codec Y) : Codec (X×Y) where
  put := fun p tail=>a.put p.1 (b.put p.2 tail)
  parse := fun xs=>do
    let (x,ys) ← a.parse xs
    let (y,tail) ← b.parse ys
    return ((x,y),tail)
  size := fun p=>a.size p.1+b.size p.2
  parse_put := by rintro ⟨x,y⟩ tail; simp [a.parse_put,b.parse_put]
  length_put := by rintro ⟨x,y⟩ tail; simp [a.length_put,b.length_put,Nat.add_assoc]

def either (a : Codec X) (b : Codec Y) : Codec (X⊕Y) where
  put := fun v tail=>match v with
    | .inl x=>false::a.put x tail
    | .inr y=>true::b.put y tail
  parse := fun
    | []=>none
    | false::xs=>do let (x,rest)←a.parse xs; return (.inl x,rest)
    | true::xs=>do let (y,rest)←b.parse xs; return (.inr y,rest)
  size := fun v=>Sum.elim a.size b.size v+1
  parse_put := by rintro (x|y) tail <;> simp [a.parse_put,b.parse_put]
  length_put := by rintro (x|y) tail <;> simp [a.length_put,b.length_put] <;> omega

def sigma {F : X → Type} (a : Codec X) (b : ∀x,Codec (F x)) : Codec ((x:X)×F x) where
  put := fun p tail=>a.put p.1 ((b p.1).put p.2 tail)
  parse := fun xs=>do
    let (x,ys) ← a.parse xs
    let (y,tail) ← (b x).parse ys
    return (⟨x,y⟩,tail)
  size := fun p=>a.size p.1+(b p.1).size p.2
  parse_put := by rintro ⟨x,y⟩ tail; simp [a.parse_put,(b x).parse_put]
  length_put := by rintro ⟨x,y⟩ tail; simp [a.length_put,(b x).length_put,Nat.add_assoc]

def unit : Codec Unit where
  put := fun _ tail=>tail
  parse := fun xs=>some ((),xs)
  size := fun _=>0
  parse_put := by rintro ⟨⟩ tail; rfl
  length_put := by simp

end Codec

def low : ℕ → ℕ → Tape → Tape
  | 0,_,tail=>tail
  | w+1,x,tail=>decide (x%2=1)::low w (x/2) tail

def readLow : ℕ → Tape → Option (ℕ×Tape)
  | 0,xs=>some (0,xs)
  | _+1,[]=>none
  | w+1,b::xs=>do
    let (x,tail) ← readLow w xs
    return ((if b then 1 else 0)+2*x,tail)

theorem low_length (w x : ℕ) (tail : Tape) : (low w x tail).length=w+tail.length := by
  induction w generalizing x with
  | zero=>simp [low]
  | succ w ih=>simp only [low,List.length_cons,ih]; omega

theorem low_inverse (w x : ℕ) (h:x<2^w) (tail : Tape) : readLow w (low w x tail)=some (x,tail) := by
  induction w generalizing x with
  | zero=>
    simp only [pow_zero] at h
    have hz : x=0 := by omega
    subst x
    rfl
  | succ w ih=>
    have hh : x/2<2^w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using h)
    rw [low,readLow,ih _ hh]
    change some (((if decide (x%2=1) then 1 else 0)+2*(x/2)),tail)=some (x,tail)
    have hx : (if decide (x%2=1) then 1 else 0)+2*(x/2)=x := by
      by_cases hx:x%2=1 <;> simp [hx] <;> omega
    rw [hx]

def addressWidth (n:ℕ) := Nat.clog 2 n

theorem width_mono {a b:ℕ} (h:a≤b) : addressWidth a≤addressWidth b :=
  Nat.clog_mono_right 2 h

def address (n:ℕ) : Codec (Fin n) where
  put := fun i=>low (addressWidth n) i.val
  parse := fun xs=>do
    let (k,tail) ← readLow (addressWidth n) xs
    if h:k<n then return (⟨k,h⟩,tail) else none
  size := fun _=>addressWidth n
  parse_put := by
    intro i tail
    have hi:i.val<2^addressWidth n := i.isLt.trans_le (Nat.le_pow_clog (by decide) _)
    simp [low_inverse _ _ hi,i.isLt]
  length_put := fun x tail=>low_length _ _ tail

def unary : ℕ → Tape → Tape
  | 0,tail=>false::tail
  | k+1,tail=>true::unary k tail

def readUnary : Tape → Option (ℕ×Tape)
  | []=>none
  | false::xs=>some (0,xs)
  | true::xs=>do let (k,t)←readUnary xs; return (k+1,t)

theorem unary_inverse (k:ℕ) (tail:Tape) : readUnary (unary k tail)=some (k,tail) := by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [unary,readUnary,ih]

theorem unary_length (k:ℕ) (tail:Tape) : (unary k tail).length=k+1+tail.length := by
  induction k with
  | zero=>simp [unary,Nat.add_comm]
  | succ k ih=>simp only [unary,List.length_cons,ih]; omega

/-- A binary header encodes its own field width. -/
def header : Codec ℕ where
  put := fun n tail=>let w:=addressWidth (n+1); unary w (low w n tail)
  parse := fun xs=>do
    let (w,ys)←readUnary xs
    readLow w ys
  size := fun n=>2*addressWidth (n+1)+1
  parse_put := by
    intro n tail
    have hn:n<2^addressWidth (n+1):=Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_pow_clog (by decide) _)
    simp [unary_inverse,low_inverse _ _ hn]
  length_put := by intro n tail; simp only [unary_length,low_length]; omega

#print axioms low_inverse
#print axioms header

end Paper7.BitStream
