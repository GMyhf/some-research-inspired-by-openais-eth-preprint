import Paper7.FeatureInterfaceLower
import Paper7.WeightedRawInput
import Paper7.FinitePrecisionIndexedPrograms

/-! Literal acquired AL1 data: each scalar is a finite byte string; every
entry of every affine matrix and bilinear tensor is printed. No field
lookup or feature-table closure is supplied for free in this archive. -/

namespace Paper7.FeatureInterface.Archive

open SharedCircuit BitStream

abbrev Vector (d : ℕ) := Fin d → Tape
abbrev Matrix (d : ℕ) := Fin d → Vector d
abbrev Tensor (d : ℕ) := Fin d → Matrix d
abbrev RawGate (r d : ℕ) := FeatureProgram.Gate (Fin r) Tape d

def gateEquiv (r d n : ℕ) : RawGate r d n ≃
    Vector d ⊕ ((Fin r × (Vector d × Vector d)) ⊕
      (((Fin n×Fin n) × (Vector d × (Matrix d × Matrix d))) ⊕
        ((Fin n×Fin n) × Tensor d))) where
  toFun
    | .constant c => .inl c
    | .input i v => .inr (.inl (i,(v false,v true)))
    | .affine i j c a b => .inr (.inr (.inl ((i,j),(c,(a,b)))))
    | .bilinear i j t => .inr (.inr (.inr ((i,j),t)))
  invFun
    | .inl c => .constant c
    | .inr (.inl (i,(f,t))) => .input i (fun b => if b then t else f)
    | .inr (.inr (.inl ((i,j),(c,(a,b))))) => .affine i j c a b
    | .inr (.inr (.inr ((i,j),t))) => .bilinear i j t
  left_inv := by
    intro g
    cases g with
    | constant | affine | bilinear => rfl
    | input i v =>
      change FeatureProgram.Gate.input i (fun b => if b then v true else v false) = .input i v
      congr 1
      funext b
      cases b <;> rfl
  right_inv := by rintro (c|⟨i,f,t⟩|⟨⟨i,j⟩,c,a,b⟩|⟨⟨i,j⟩,t⟩) <;> rfl

def record (r d n : ℕ) : Codec (RawGate r d n) :=
  let v := WeightedRaw.vector (sequence Codec.flag) d
  let m := WeightedRaw.vector v d
  let t := WeightedRaw.vector m d
  let ports := (address n).pair (address n)
  (v.either (((address r).pair (v.pair v)).either
    ((ports.pair (v.pair (m.pair m))).either (ports.pair t)))).via (gateEquiv r d n)

abbrev Description (r : ℕ) := (d : ℕ) × BitStream.File (RawGate r d) × Fin d

def description (r : ℕ) : Codec (Description r) :=
  header.sigma (fun d => (BitStream.dag (record r d)).pair (address d))

abbrev Complete := (r : ℕ) × Description r
def complete : Codec Complete := header.sigma description

def file {r : ℕ} (a : Description r) : Tape := complete.bits ⟨r,a⟩

theorem parsed {r : ℕ} (a : Description r) : complete.parse (file a) = some (⟨r,a⟩,[]) :=
  complete.parse_bits _

theorem file_injective : Function.Injective (fun a : Complete => complete.bits a) := by
  intro a b h
  have hh := congrArg complete.parse h
  rw [Codec.parse_bits,Codec.parse_bits] at hh
  exact congrArg Prod.fst (Option.some.inj hh)

def records {r : ℕ} (a : Description r) := a.2.1.1
def dimension {r : ℕ} (a : Description r) := a.1
def body {r : ℕ} (a : Description r) := a.2.1.2.1
def out {r : ℕ} (a : Description r) := a.2.1.2.2
def coordinate {r : ℕ} (a : Description r) := a.2.2

def meaning {K : Type} (value : Tape → K) {r : ℕ} (a : Description r) :
    Program (FeatureProgram.Gate (Fin r) K (dimension a)) (records a) :=
  FeatureProgram.map value (body a)

def width {r : ℕ} (a : Description r) := FeatureContexts.width (FeatureProgram.erase (body a))

theorem meaning_width {K : Type} (value : Tape → K) {r : ℕ} (a : Description r) :
    FeatureContexts.width (FeatureProgram.erase (meaning value a)) = (width a) := by
  rw [meaning,FeatureProgram.erase_map]
  rfl

variable {K : Type} [Field K]

/-- The acquired tables are certified against every primitive of the
original ordinary shared graph, including its flags and controls. -/
structure LocalCertificate (value : Tape → K) {r : ℕ} (a : Description r)
    (count : (Fin r → Bool) → K) where
  State : Type
  Op : ℕ → Type
  original : Program Op (records a)
  execute : (Fin r → Bool) → {n : ℕ} → Op n → (Fin n → State) → State
  observe : State → Fin (dimension a) → K
  transition : {n : ℕ} → Op n → FeatureProgram.Gate (Fin r) K (dimension a) n
  local_correct : ∀ x {n} (g : Op n) old,
    FeatureProgram.Gate.value x (transition g) (fun i => observe (old i)) = observe (execute x g old)
  same_records : FeatureProgram.translate transition original = meaning value a
  ordinary_correct : ∀ x, observe (original.run (execute x) (out a)) (coordinate a) = count x

theorem certified {value : Tape → K} {r : ℕ} {a : Description r}
    {count : (Fin r → Bool) → K} (h : LocalCertificate value a count) (x : Fin r → Bool) :
    FeatureProgram.values (meaning value a) x (out a) (coordinate a) = count x := by
  rw [←h.same_records,FeatureProgram.translated_values h.execute h.transition h.observe h.local_correct]
  exact h.ordinary_correct x

end Paper7.FeatureInterface.Archive

#print axioms Paper7.FeatureInterface.Archive.parsed
#print axioms Paper7.FeatureInterface.Archive.certified
