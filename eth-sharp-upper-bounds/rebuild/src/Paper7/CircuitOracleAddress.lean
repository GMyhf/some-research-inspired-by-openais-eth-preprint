import Paper7.CircuitOraclePlan
import Paper7.CircuitLanguageFields

/-! Raw and derived addresses in one ordinary binary query alphabet.
Noncanonical padding, incomplete names and malformed tags are rejected. -/

namespace Paper7.CircuitLanguages.Relativized
open CircuitEncoding.Code
abbrev Word := List Bool
abbrev Raw := Word×Word

inductive Address where
  | invalid
  | raw (x y : Word)
  | derived (payload : Word)
  deriving DecidableEq

def header (z : Word) := Fields.unary z.length++z

def splitHeader (s : Word) : Option (Word×Word) := do
  let (m,t) ← readUnary s
  if m≤t.length then some (t.take m,t.drop m) else none

theorem split_header (z t : Word) : splitHeader (header z++t)=some (z,t) := by
  rw [header,List.append_assoc,splitHeader,Fields.read_unary]
  simp

def raw (x y : Word) : Word := false::(header x++y)

def derived (pad : Word→ℕ) (z : Word) : Word :=
  true::(header z++List.replicate (pad z-(2*z.length+2)) false)

def decode (pad : Word→ℕ) : Word→Address
  | [] => .invalid
  | false::s => match splitHeader s with
    | none => .invalid
    | some (x,y) => .raw x y
  | true::s => match splitHeader s with
    | none => .invalid
    | some (z,_) => if derived pad z=true::s then .derived z else .invalid

theorem raw_roundtrip (pad : Word→ℕ) (x y : Word) : decode pad (raw x y)=.raw x y := by
  rw [raw,decode,split_header]

theorem derived_roundtrip (pad : Word→ℕ) (z : Word) : decode pad (derived pad z)=.derived z := by
  conv_lhs => rw [derived,decode,split_header]
  exact if_pos rfl

theorem header_size (z : Word) : (header z).length=2*z.length+1 := by
  simp [header,Fields.unary]
  omega

theorem raw_size (x y : Word) : (raw x y).length=2*x.length+2+y.length := by
  simp [raw,header_size]
  omega

theorem derived_size (pad : Word→ℕ) (z : Word) (large : 2*z.length+2≤pad z) :
    (derived pad z).length=pad z := by
  simp [derived,header_size]
  omega

theorem decoded_derived (pad : Word→ℕ) (q z : Word) (ok : decode pad q=.derived z) :
    q=derived pad z := by
  cases q with
  | nil => simp [decode] at ok
  | cons bit t =>
    cases bit with
    | false => simp only [decode] at ok; split at ok <;> contradiction
    | true =>
      simp only [decode] at ok
      split at ok
      · contradiction
      · rename_i a z' tail hit
        split at ok
        · rename_i valid
          cases ok
          exact valid.symm
        · contradiction

theorem split_reconstruct (s x y : Word) (ok : splitHeader s=some (x,y)) : s=header x++y := by
  have unary_inv (t : Word) (n : ℕ) (rest : Word) (h : readUnary t=some (n,rest)) :
      t=Fields.unary n++rest := by
    induction t generalizing n with
    | nil => simp [readUnary] at h
    | cons b t ih =>
      cases b with
      | false => cases h; rfl
      | true =>
        simp only [readUnary] at h
        cases v : readUnary t with
        | none => simp [v] at h
        | some p =>
          obtain ⟨k,p⟩ := p
          simp [v] at h
          rcases h with ⟨rfl,rfl⟩
          rw [ih _ v]
          simp [Fields.unary,List.replicate_succ]
  simp only [splitHeader] at ok
  cases h : readUnary s with
  | none => simp [h] at ok
  | some p =>
    obtain ⟨n,t⟩ := p
    rw [h] at ok
    change (if n≤t.length then some (t.take n,t.drop n) else none)=some (x,y) at ok
    split at ok
    · rename_i length
      cases ok
      rw [unary_inv _ _ _ h]
      simp [header,List.append_assoc,Nat.min_eq_left length]
    · contradiction

theorem decoded_raw (pad : Word→ℕ) (q x y : Word) (ok : decode pad q=.raw x y) :
    q=raw x y := by
  cases q with
  | nil => simp [decode] at ok
  | cons bit t =>
    cases bit with
    | false =>
      simp only [decode] at ok
      split at ok
      · contradiction
      · rename_i a x' y' h
        cases ok
        exact congrArg (false::·) (split_reconstruct _ _ _ h)
    | true => simp only [decode] at ok; split at ok; contradiction; split at ok <;> contradiction

end Paper7.CircuitLanguages.Relativized
#print axioms Paper7.CircuitLanguages.Relativized.decoded_derived
#print axioms Paper7.CircuitLanguages.Relativized.decoded_raw
