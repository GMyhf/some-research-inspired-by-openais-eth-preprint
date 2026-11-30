import Mathlib.Data.List.Basic

namespace SharpUpper.Canonical
abbrev Word := List Bool
abbrev Rows := List (List Nat)

def tally (n : Nat) : Word := List.replicate n true
def unary (n : Nat) : Word := tally n ++ [false]

def frame : Word → Word
  | [] => [false]
  | b :: xs => true :: b :: frame xs

def encodeList (enc : α → Word) : List α → Word
  | [] => [false]
  | a :: as => true :: (frame (enc a) ++ encodeList enc as)

def source (n : Nat) (rows : Rows) : Word := unary n ++ encodeList (encodeList unary) rows

def readNat : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (readNat xs).map (fun (v, tail) => (v + 1, tail))

def readFrame : Word → Option (Word × Word)
  | [] => none
  | false :: xs => some ([], xs)
  | true :: [] => none
  | true :: b :: xs => (readFrame xs).map (fun (data, tail) => (b :: data, tail))

def readList (decode : Word → Option α) : Nat → Word → Option (List α × Word)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, false :: tail => some ([], tail)
  | fuel + 1, true :: tail => do
      let (payload, next) ← readFrame tail
      let a ← decode payload
      let (as, rest) ← readList decode fuel next
      pure (a :: as, rest)

def exactly (parse : Word → Option (α × Word)) (w : Word) : Option α := do
  let (v, tail) ← parse w
  if tail.isEmpty then some v else none

def decodeClause (w : Word) : Option (List Nat) :=
  exactly (readList (exactly readNat) w.length) w

def parse (w : Word) : Option (Nat × Rows) := do
  let (n, body) ← readNat w
  let rows ← exactly (readList decodeClause body.length) body
  pure (n, rows)

theorem readNat_unary (n : Nat) (tail : Word) :
    readNat (unary n ++ tail) = some (n, tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (readNat (unary n ++ tail)).map (fun (v,t) => (v+1,t)) = _
    rw [ih]
    rfl
theorem readFrame_frame (data tail : Word) :
    readFrame (frame data ++ tail) = some (data, tail) := by
  induction data with
  | nil => rfl
  | cons b bs ih => simp [frame, readFrame, ih]

theorem readList_encode {enc : α → Word} {dec : Word → Option α} (xs : List α)
    (succFuel : xs.length + 1 ≤ fuel) (correct : ∀ a ∈ xs, dec (enc a) = some a)
    (tail : Word) : readList dec fuel (encodeList enc xs ++ tail) = some (xs, tail) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel with
    | zero => simp at succFuel
    | succ fuel => rfl
  | cons a as ih =>
    cases fuel with
    | zero => simp at succFuel
    | succ fuel =>
      have aok := correct a (by simp)
      have asok := correct
      have f : as.length + 1 ≤ fuel := by simp at succFuel; omega
      have successor := ih f (fun v hv => asok v (by simp [hv]))
      simp [encodeList, readList, List.append_assoc, readFrame_frame, aok, successor]

theorem encodeList_length (enc : α → Word) (xs : List α) : xs.length + 1 ≤ (encodeList enc xs).length := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [encodeList, List.length_cons, List.length_append]
    cases h : enc a <;> simp [frame] <;> omega

theorem decodeClause_encode (row : List Nat) : decodeClause (encodeList unary row) = some row := by
  have ok (a : Nat) : exactly readNat (unary a) = some a := by
    have h := readNat_unary a []
    rw [List.append_nil] at h
    simp [exactly, h]
  have h := readList_encode (enc := unary) (dec := exactly readNat) row
    (encodeList_length unary row) (fun a _ => ok a) []
  rw [List.append_nil] at h
  rw [decodeClause, exactly, h]; rfl
theorem parse_source (n : Nat) (rows : Rows) : parse (source n rows) = some (n, rows) := by
  unfold parse source
  rw [readNat_unary]
  have h := readList_encode (enc := encodeList unary) (dec := decodeClause) rows
    (encodeList_length (encodeList unary) rows) (fun a _ => decodeClause_encode a) []
  rw [List.append_nil] at h
  simp [exactly, h]

/-- CP74 pairWord: unary length, then the two payloads without escape bits. -/
def pair (x y : Word) : Word := unary x.length ++ (x ++ y)

def serial (rows : List Word) : Word := rows.flatMap (fun r => pair r [])

def signed (literalCode : Nat) : Word :=
  pair (tally (literalCode / 2)) [decide (literalCode % 2 = 1)]

def row (codes : List Nat) : Word := pair (tally codes.length) (serial (codes.map signed))

/-- Ragged physical rows without converting to a semantic object or resorting. -/
def rowRecords (rows : Rows) : Word := serial (rows.map row)

def numericFields (n k : Nat) (rows : Rows) : Word :=
  pair (tally n) (pair (tally rows.length) (pair (tally k) (rowRecords rows)))

def translate (k : Nat) (w : Word) : Option Word :=
  (parse w).map (fun (n, rows) => numericFields n k rows)

theorem translate_source (n k : Nat) (rows : Rows) :
    translate k (source n rows) = some (numericFields n k rows) := by simp [translate, parse_source]

theorem signed_code (v : Nat) (positive : Bool) :
    signed (2 * v + if positive then 1 else 0) = pair (tally v) [positive] := by
  cases positive <;> simp [signed, show (2*v+1)/2=v by omega]

theorem pair_length (x y : Word) : (pair x y).length = 2*x.length+1+y.length := by
  simp [pair, unary, tally]
  omega

theorem frame_length (x : Word) : (frame x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp [frame, ih]; omega

theorem encoded_cons_length (enc : α → Word) (a : α) (as : List α) :
    (encodeList enc (a :: as)).length = 2*(enc a).length+2+(encodeList enc as).length := by
  simp [encodeList, frame_length]
  omega

theorem serial_cons_length (x : Word) (xs : List Word) :
    (serial (x::xs)).length = 2*x.length+1+(serial xs).length := by
  simp [serial, pair_length]

theorem signed_length (u : Nat) : (signed u).length ≤ u+2 := by
  simp [signed, pair_length, tally]
  omega

theorem port_serial_length (row : List Nat) :
    2*row.length+(serial (row.map signed)).length+1 ≤ 2*(encodeList unary row).length := by
  induction row with
  | nil => decide
  | cons u us ih =>
    simp only [List.length_cons, List.map_cons, serial_cons_length, encoded_cons_length,
      unary, tally, List.length_append, List.length_replicate]
    have ht := signed_length u
    omega

theorem row_length (codes : List Nat) : (row codes).length ≤ 2*(encodeList unary codes).length := by
  simpa [row, pair_length, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, tally] using port_serial_length codes

theorem rowRecords_length (rows : Rows) :
    (rowRecords rows).length ≤ 2*(encodeList (encodeList unary) rows).length := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    unfold rowRecords at ih ⊢
    rw [List.map_cons, serial_cons_length, encoded_cons_length]
    have h := row_length r
    omega

theorem numericFields_length (n k : Nat) (rows : Rows) :
    (numericFields n k rows).length ≤ 4*((source n rows).length+k+1) := by
  have hp := rowRecords_length rows
  have hl := encodeList_length (encodeList unary) rows
  simp only [numericFields, pair_length, tally, List.length_replicate, source, unary,
    List.length_append, List.length_singleton]
  omega

/-- Exactly the CP74 header shape: tuple [n,m,k], nested row block and no marks. -/
def cpTuple (n m k : Nat) : Word := pair (tally n) (pair (tally m) (pair (tally k) []))

def cpInput (n k : Nat) (rows : Rows) : Word :=
  pair (cpTuple n rows.length k) (pair (rowRecords rows) (List.replicate n false))

def translateInput (k : Nat) (w : Word) : Option Word :=
  (parse w).map (fun (n, rows) => cpInput n k rows)

theorem translateInput_source (n k : Nat) (rows : Rows) :
    translateInput k (source n rows) = some (cpInput n k rows) := by
  simp [translateInput, parse_source]

theorem cpInput_length (n k : Nat) (rows : Rows) :
    (cpInput n k rows).length ≤ 20*((source n rows).length+k+1) := by
  have hp := rowRecords_length rows
  have hl := encodeList_length (encodeList unary) rows
  simp only [cpInput, cpTuple, pair_length, tally, List.length_replicate, source, unary,
    List.length_append, List.length_singleton, List.length_nil]
  omega

#print axioms translateInput_source
#print axioms cpInput_length

#print axioms numericFields_length

#print axioms readNat_unary
#print axioms readFrame_frame
#print axioms readList_encode
#print axioms parse_source
#print axioms translate_source
#print axioms signed_code
end SharpUpper.Canonical







