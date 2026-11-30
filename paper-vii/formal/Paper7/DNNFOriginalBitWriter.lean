import Paper7.DNNFOriginalFile
import Paper7.WordMemorySortCircuit

/-! Serialize true indexed DAG gate rows with physical input and output
bits. A bounded gate circuit controls an explicitly charged bit-stream
transducer. Its output is the existing prefix codec, including compressed
record choices and ordered child pointers. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream

abbrev PairBit := Bool × Bool

/-- Each pair stores an enable bit followed by a data bit. The transducer
reads those two input bits and, exactly when enabled, writes one data bit. -/
def write : List PairBit → Tape → Tape × ℕ
  | [],tail => (tail,0)
  | (active,bit)::xs,tail =>
    let rest := write xs tail
    if active then (bit::rest.1,rest.2+3) else (rest.1,rest.2+2)

def emit (xs : List PairBit) (tail : Tape) := (write xs tail).1

theorem emit_cons (a b : Bool) (xs : List PairBit) (tail : Tape) :
    emit ((a,b)::xs) tail = if a then b::emit xs tail else emit xs tail := by cases a <;> rfl

theorem emit_append (xs ys : List PairBit) (tail : Tape) :
    emit (xs++ys) tail = emit xs (emit ys tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => obtain ⟨a,b⟩ := x; cases a <;> simp [emit_cons,ih]

theorem write_cost (xs : List PairBit) (tail : Tape) : (write xs tail).2 ≤ 3*xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => obtain ⟨a,b⟩ := x; cases a <;> simp [write] <;> omega

def enable (on : Bool) (xs : Tape) : List PairBit := xs.map (fun b => (on,b))

theorem emit_enable (b : Bool) (xs tail : Tape) :
    emit (enable b xs) tail = if b then xs++tail else tail := by
  induction xs with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b <;> simp only [enable,List.map_cons,emit_cons,Bool.false_eq_true,if_false,if_true,
      List.cons_append] at * <;> simp [ih]

def digits (w x : ℕ) := List.ofFn (fun i : Fin w => x.testBit i.val)

theorem digits_low (w x : ℕ) (tail : Tape) : digits w x ++ tail = low w x tail := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    simp only [digits,List.ofFn_succ,Fin.val_zero,Nat.testBit_zero,Fin.val_succ,Nat.testBit_succ,
      List.cons_append,low]
    rw [←ih]
    rfl

inductive GatePin (A n : ℕ) where
  | nonConstant | branch | flag
  | label (j : Fin A)
  | child (side : Bool) (j : Fin (addressWidth n))

inductive Slot (A n : ℕ) where
  | first | second | flag
  | label (j : Fin A)
  | child (side : Bool) (j : Fin (addressWidth n))

def slots (A n : ℕ) : List (Slot A n) :=
  [.first,.second] ++ (List.finRange A).map Slot.label ++ [.flag] ++
    (List.finRange (addressWidth n)).map (Slot.child false) ++
    (List.finRange (addressWidth n)).map (Slot.child true)

def controls (A n : ℕ) : Block (GatePin A n) (Unit ⊕ (Unit ⊕ Unit)) :=
  .fork (.constant true) (.fork (.binary (fun a b => a && !b) .nonConstant .branch)
    (.binary (· && ·) .nonConstant .branch))

/-- The output side 'false' names the enable wire and 'true' names the data
wire. Every one of the fixed candidate fields is delivered in this form. -/
def gateWriter (A n : ℕ) : Block (GatePin A n) (Slot A n × Bool) :=
  (controls A n).retain.project (fun z => match z with
    | (.first,false) | (.flag,false) => .inr (.inl ())
    | (.first,true) | (.second,false) => .inl .nonConstant
    | (.second,true) => .inl .branch
    | (.flag,true) => .inl .flag
    | (.label _,false) => .inr (.inr (.inl ()))
    | (.label j,true) => .inl (.label j)
    | (.child _ _,false) => .inr (.inr (.inr ()))
    | (.child side j,true) => .inl (.child side j))

theorem gateWriter_cost (A n : ℕ) : (gateWriter A n).gates = 3 := rfl

def gatePins {V : Type} {m n : ℕ} (names : V ≃ Fin m) (g : Gate V (Fin n)) :
    GatePin (addressWidth m) n → Bool
  | .nonConstant => match g with | .const _ => false | _ => true
  | .branch => match g with | .branch .. => true | _ => false
  | .flag => match g with | .const b | .lit _ b | .branch b _ => b
  | .label j => match g with | .lit a _ => (names a).val.testBit j.val | _ => false
  | .child side j => match g with | .branch _ f => (f side).val.testBit j.val | _ => false

def packet {A n : ℕ} (w : Slot A n × Bool → Bool) :=
  (slots A n).map (fun j => (w (j,false),w (j,true)))

def oneGate {V : Type} {m n : ℕ} (names : V ≃ Fin m) (g : Gate V (Fin n)) :=
  packet ((gateWriter _ _).run (gatePins names g))

theorem packet_bits {A n : ℕ} (v : GatePin A n→Bool) :
    packet ((gateWriter A n).run v) =
    [(true,v .nonConstant),(v .nonConstant,v .branch)] ++
    enable (v .nonConstant && !(v .branch)) (List.ofFn (fun j => v (.label j))) ++
    [(true,v .flag)] ++
    enable (v .nonConstant && v .branch) (List.ofFn (fun j => v (.child false j))) ++
    enable (v .nonConstant && v .branch) (List.ofFn (fun j => v (.child true j))) := by
  simp only [packet,slots,List.map_append,List.map_cons,List.map_nil,List.map_map,
    enable,List.ofFn_eq_map]
  rfl

theorem gate_exact {V : Type} {m n : ℕ} (names : V ≃ Fin m) (g : Gate V (Fin n)) (tail : Tape) :
    emit (oneGate names g) tail = (gate ((address m).via names) n).put g tail := by
  unfold oneGate
  rw [packet_bits]
  simp only [emit_append,emit_enable,emit_cons]
  cases g with
  | const b => rfl
  | lit a b =>
    change true::false::(digits (addressWidth m) (names a).val ++ b::tail) = _
    rw [digits_low]
    rfl
  | branch b f =>
    change true::true::b::(digits (addressWidth n) (f false).val ++ (digits (addressWidth n) (f true).val ++ tail)) = _
    rw [digits_low,digits_low]
    rfl

theorem packet_size {A n : ℕ} (v : Slot A n × Bool → Bool) :
    (packet v).length = 3+A+2*addressWidth n := by
  simp [packet,slots]
  omega

def rowPackets {V : Type} {m : ℕ} (names : V ≃ Fin m) : (n : ℕ) → Rows V n → List PairBit
  | 0,_ => []
  | n+1,f => rowPackets names n (fun i => f i.castSucc) ++ oneGate names (f (Fin.last n))

theorem rows_exact {V : Type} {m : ℕ} (names : V ≃ Fin m) (n : ℕ) (f : Rows V n) (tail : Tape) :
    emit (rowPackets names n f) tail = (records ((address m).via names) n).put f tail := by
  induction n generalizing tail with
  | zero => rfl
  | succ n ih => rw [rowPackets,emit_append,gate_exact,ih]; rfl

theorem rows_size {V : Type} {m : ℕ} (names : V ≃ Fin m) (n : ℕ) (f : Rows V n) :
    (rowPackets names n f).length ≤ n*(3+addressWidth m+2*addressWidth n) := by
  induction n with
  | zero => simp [rowPackets]
  | succ n ih =>
    rw [rowPackets,List.length_append,oneGate,packet_size,Nat.succ_mul n]
    have cap : 3+addressWidth m+2*addressWidth n ≤ 3+addressWidth m+2*addressWidth (n+1) := by
      have : addressWidth n ≤ addressWidth (n+1) := width_mono (Nat.le_succ n)
      omega
    exact Nat.add_le_add ((ih _).trans (Nat.mul_le_mul_left n cap)) cap

def filePacket {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) :=
  enable true (header.bits g) ++ rowPackets names g D.node ++ enable true (digits (addressWidth g) D.root.val)

theorem unary_append (w : ℕ) (xs tail : Tape) : unary w xs ++ tail = unary w (xs++tail) := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [unary,List.cons_append,ih]

theorem header_append (n : ℕ) (suffix : Tape) : header.bits n ++ suffix = header.put n suffix := by
  change unary _ (low _ n []) ++ suffix = unary _ (low _ n suffix)
  rw [unary_append,←digits_low,←digits_low,List.append_nil]

theorem writer_exact {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) :
    emit (filePacket names D) [] = (file ((address m).via names)).bits ⟨g,D⟩ := by
  simp only [filePacket,emit_append,emit_enable,↓reduceIte]
  rw [digits_low,rows_exact]
  exact header_append g _

theorem filePacket_size {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) :
    (filePacket names D).length ≤ bitsBound g (addressWidth m) := by
  have rows := rows_size names g D.node
  simp only [filePacket,List.length_append,enable,List.length_map,Codec.bit_length,digits,List.length_ofFn]
  change 2*addressWidth (g+1)+1+_+_ ≤ _
  unfold bitsBound
  omega

theorem writer_cost {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) :
    (write (filePacket names D) []).2 ≤ 3*bitsBound g (addressWidth m) :=
  (write_cost _ _).trans (Nat.mul_le_mul_left 3 (filePacket_size names D))

theorem writer_decodes {V : Type} {m g : ℕ} (names : V ≃ Fin m) (D : DAG V g) :
    (file ((address m).via names)).parse (emit (filePacket names D) []) = some (⟨g,D⟩,[]) := by
  rw [writer_exact,Codec.parse_bits]

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.writer_exact
