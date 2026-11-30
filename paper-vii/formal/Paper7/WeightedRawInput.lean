import Paper7.FinitePrecisionStreamWeighted
import Paper7.FinitePrecisionIndexedNand

/-! The original M1 input, before any comparison expression or circuit exists.
Every declared variable has two explicit bit words, including unused variables.
The file contains a self-delimited list of heterogeneous word pairs followed by
the source CNF.  A row's declared width is checked by the dependent decoder.
Zero widths are admitted by the construction; M1's positive-width case follows.
-/

namespace Paper7.WeightedRaw
open BitStream DefinitionalCNF WeightedCNF BooleanExpressions SharedCircuit
open scoped BigOperators

def emptyVector (X : Type) : (Fin 0 → X) ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => Fin.elim0
  left_inv := fun _ => funext (fun i => i.elim0)
  right_inv := fun x => by cases x; rfl

def splitVector (X : Type) (n : ℕ) : (Fin (n+1) → X) ≃ X × (Fin n → X) where
  toFun := fun f => (f 0, fun i => f i.succ)
  invFun := fun x => Fin.cases x.1 x.2
  left_inv := fun _ => funext (Fin.cases rfl (fun _ => rfl))
  right_inv := fun _ => rfl

def vector {X : Type} (c : Codec X) : (n : ℕ) → Codec (Fin n → X)
  | 0 => Codec.unit.via (emptyVector X)
  | n+1 => (c.pair (vector c n)).via (splitVector X n)

theorem vector_size {X : Type} (c : Codec X) (n : ℕ) (x : Fin n → X) :
    (vector c n).size x = ∑i, c.size (x i) := by
  induction n with
  | zero => simp [vector,Codec.via,Codec.unit]
  | succ n ih =>
    change c.size (x 0) + (vector c n).size (fun i => x i.succ) = _
    rw [ih,Fin.sum_univ_succ]

theorem bits_size (n : ℕ) (x : Fin n → Bool) : (vector Codec.flag n).size x = n := by
  rw [vector_size]; simp [Codec.flag]

abbrev Row := (b : ℕ) × (Fin b → Bool) × (Fin b → Bool)

def row : Codec Row := header.sigma (fun b => (vector Codec.flag b).pair (vector Codec.flag b))

theorem row_size (a : Row) : row.size a = 2*addressWidth (a.1+1)+1+2*a.1 := by
  change 2*addressWidth (a.1+1)+1 + ((vector Codec.flag a.1).size a.2.1 +
    (vector Codec.flag a.1).size a.2.2) = _
  rw [bits_size,bits_size]; omega

abbrev Input := (ws : List Row) × CNF (Fin ws.length)

def file : Codec Input := (sequence row).sigma (fun ws => BitStream.formula (address ws.length))

def width (p : Input) (i : Fin p.1.length) : ℕ := (p.1.get i).1
def weight (p : Input) (i : Fin p.1.length) (b : Bool) : Fin (width p i) → Bool :=
  if b then (p.1.get i).2.2 else (p.1.get i).2.1
def value (p : Input) (i : Fin p.1.length) (b : Bool) : ℕ := FiniteThreshold.number (weight p i b)
def literals (p : Input) : ℕ := (p.2.map List.length).sum
def totalWidth (p : Input) : ℕ := ∑i, width p i
def scale (p : Input) : ℕ := 1 + p.1.length + totalWidth p + p.2.length + literals p

theorem widths_list (p : Input) : totalWidth p = (p.1.map Sigma.fst).sum := by
  rw [totalWidth,←List.sum_ofFn]
  have e : List.ofFn (width p) = p.1.map Sigma.fst := by
    calc
      _ = (List.ofFn p.1.get).map Sigma.fst := by rw [List.map_ofFn]; rfl
      _ = _ := by rw [List.ofFn_get]
  rw [e]

theorem formula_size {r : ℕ} (F : CNF (Fin r)) :
    (BitStream.formula (address r)).size F =
      1+2*F.length+(addressWidth r+2)*(F.map List.length).sum := by
  induction F with
  | nil => rfl
  | cons C F ih =>
    have hc : (sequence ((address r).pair Codec.flag)).size C =
        1+(addressWidth r+2)*C.length := by
      induction C with
      | nil => rfl
      | cons l C ih =>
        change 1+(addressWidth r+1)+(sequence ((address r).pair Codec.flag)).size C = _
        rw [ih,List.length_cons,Nat.mul_add]; omega
    change 1+(sequence ((address r).pair Codec.flag)).size C+
      (BitStream.formula (address r)).size F = _
    rw [hc,ih]
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem rows_lower (ws : List Row) :
    1+ws.length+2*(ws.map Sigma.fst).sum ≤ (sequence row).size ws := by
  induction ws with
  | nil => exact le_rfl
  | cons a ws ih =>
    change _ ≤ 1+row.size a+(sequence row).size ws
    rw [row_size]
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem size_lower (p : Input) : scale p ≤ (file.bits p).length := by
  rw [Codec.bit_length]
  change _ ≤ (sequence row).size p.1+(BitStream.formula (address p.1.length)).size p.2
  rw [formula_size]
  have a := rows_lower p.1
  have b : 2*literals p ≤ (addressWidth p.1.length+2)*literals p := by
    exact Nat.mul_le_mul_right _ (by omega)
  unfold scale
  rw [widths_list]
  change _ ≤ (sequence row).size p.1+(1+2*p.2.length+
    (addressWidth p.1.length+2)*literals p)
  omega

theorem parsed (p : Input) : file.parse (file.bits p) = some (p,[]) := file.parse_bits p

theorem value_legal (p : Input) (i : Fin p.1.length) (b : Bool) :
    value p i b < 2^(width p i) := FiniteThreshold.number_lt _

theorem actual_bits (p : Input) (i : Fin p.1.length) (b : Bool) :
    FiniteThreshold.digits (width p i) (value p i b) = weight p i b := by
  apply FiniteThreshold.number_injective
  exact FiniteThreshold.number_digits _ _ (value_legal p i b)

theorem gate_bound (p : Input) :
    SerializedWeights.budget (width p) p.2 ≤ 46*scale p := by
  unfold SerializedWeights.budget scale totalWidth literals
  omega

theorem raw_gate_bound (p : Input) :
    SerializedWeights.budget (width p) p.2 ≤ 46*(file.bits p).length :=
  (gate_bound p).trans (Nat.mul_le_mul_left _ (size_lower p))

end Paper7.WeightedRaw
#print axioms Paper7.WeightedRaw.parsed
#print axioms Paper7.WeightedRaw.size_lower
#print axioms Paper7.WeightedRaw.raw_gate_bound
