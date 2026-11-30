import Paper7.UniversalPhysicalArithmetic

/-! Prefix files for shared arithmetic programs. Arbitrary constant strings
are length-framed bit lists. Each instruction keeps its existing predecessor
indices; a hard pin changes only an input instruction. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream

def gateEquiv (I:Type) (n:ℕ) :
    RawGate I n ≃ I ⊕ (Tape ⊕ ((Fin n×Fin n) ⊕ ((Fin n×Fin n) ⊕ ((Fin n×Fin n) ⊕ Fin n)))) where
  toFun
    | .input i=>.inl i
    | .constant c=>.inr (.inl c)
    | .add i j=>.inr (.inr (.inl (i,j)))
    | .sub i j=>.inr (.inr (.inr (.inl (i,j))))
    | .mul i j=>.inr (.inr (.inr (.inr (.inl (i,j)))))
    | .oneMinus i=>.inr (.inr (.inr (.inr (.inr i))))
  invFun
    | .inl i=>.input i
    | .inr (.inl c)=>.constant c
    | .inr (.inr (.inl (i,j)))=>.add i j
    | .inr (.inr (.inr (.inl (i,j))))=>.sub i j
    | .inr (.inr (.inr (.inr (.inl (i,j)))))=>.mul i j
    | .inr (.inr (.inr (.inr (.inr i))))=>.oneMinus i
  left_inv:=by intro g;cases g <;> rfl
  right_inv:=by rintro (i|c|ij|ij|ij|i) <;> rfl

def record {I:Type} (a:Codec I) (n:ℕ) : Codec (RawGate I n) :=
  (a.either ((sequence Codec.flag).either
    (((address n).pair (address n)).either (((address n).pair (address n)).either
      (((address n).pair (address n)).either (address n)))))).via (gateEquiv I n)

theorem constant_size (c:Tape) : (sequence Codec.flag).size c=2*c.length+1 := by
  change listSize Codec.flag c=2*c.length+1
  rw [list_price]
  simp [Codec.flag];omega

theorem record_positive {I:Type} (a:Codec I) {n:ℕ} (g:RawGate I n) : 1≤(record a n).size g := by
  cases g <;> simp [record,Codec.via,gateEquiv,Codec.either,Codec.pair,Codec.flag,BitStream.address]

theorem program_lower {I:Type} (a:Codec I) {n:ℕ} (p:Program (RawGate I) n) :
    n≤(BitStream.program (record a) n).size p := by
  induction p with
  | empty=>exact le_rfl
  | @push n p g ih=>
    change n+1≤(record a n).size g+(BitStream.program (record a) n).size p
    have h:=record_positive a g;omega

def file {I:Type} (a:Codec I) : Codec (BitStream.File (RawGate I)) := BitStream.dag (record a)

theorem parsed {I:Type} (a:Codec I) (p:BitStream.File (RawGate I)) :
    (file a).parse ((file a).bits p)=some (p,[]) := (file a).parse_bits p

theorem file_lower {I:Type} (a:Codec I) (p:BitStream.File (RawGate I)) :
    p.1≤((file a).bits p).length := by
  rw [Codec.bit_length]
  change p.1≤BitStream.header.size p.1+
    ((BitStream.program (record a) p.1).size p.2.1+(BitStream.address p.1).size p.2.2)
  have h:=program_lower a p.2.1;omega

theorem replacement_size {I J K:Type} [Zero K] [One K] (e:Constants K)
    (a:Codec I) (b:Codec J) (w:J→I⊕Bool) (W:ℕ) (bounds:∀i,a.size i≤W)
    {n:ℕ} (g:RawGate J n) :
    (record a n).size (replaceGate e w g)≤(record b n).size g+W+2*e.budget+3 := by
  cases g with
  | input j=>
    cases h:w j with
    | inl i=>
      simp only [replaceGate,h]
      change a.size i+1≤b.size j+1+W+2*e.budget+3
      have hi:=bounds i;omega
    | inr v=>
      simp only [replaceGate,h]
      change (sequence Codec.flag).size (e.bit v)+2≤b.size j+1+W+2*e.budget+3
      rw [constant_size]
      have hi:=e.bit_length v;omega
  | constant c=>simp [replaceGate,record,Codec.via,gateEquiv,Codec.either];omega
  | add i j=>simp [replaceGate,record,Codec.via,gateEquiv,Codec.either];omega
  | sub i j=>simp [replaceGate,record,Codec.via,gateEquiv,Codec.either];omega
  | mul i j=>simp [replaceGate,record,Codec.via,gateEquiv,Codec.either];omega
  | oneMinus i=>simp [replaceGate,record,Codec.via,gateEquiv,Codec.either];omega

structure Written {I:Type} (n:ℕ) where
  body : Program (RawGate I) n
  tape : Tape
  reads : ℕ
  writes : ℕ
  queries : ℕ

def lookupFee {J:Type} (fee:J→ℕ) {n:ℕ} : RawGate J n→ℕ
  | .input j=>fee j
  | _=>0

/-- The suffix writer allocates only the new instruction. Previous output
is passed as its tail and is not renamed or recopied. -/
def write {I J K:Type} [Zero K] [One K] (e:Constants K) (a:Codec I) (b:Codec J)
    (w:J→I⊕Bool) (fee:J→ℕ) : {n:ℕ}→Program (RawGate J) n→Written (I:=I) n
  | _,.empty=>⟨.empty,[],0,0,0⟩
  | n+1,.push p g=>
    let old:=write e a b w fee p
    let next:=replaceGate e w g
    ⟨.push old.body next,(record a n).put next old.tape,
      old.reads+(record b n).size g,
      old.writes+(record a n).size next,
      old.queries+lookupFee fee g+1⟩

theorem written {I J K:Type} [Zero K] [One K] (e:Constants K) (a:Codec I) (b:Codec J)
    (w:J→I⊕Bool) (fee:J→ℕ) {n:ℕ} (p:Program (RawGate J) n) :
    (write e a b w fee p).body=replace e w p ∧
    (write e a b w fee p).tape=(BitStream.program (record a) n).bits (replace e w p) ∧
    (write e a b w fee p).reads=(BitStream.program (record b) n).size p ∧
    (write e a b w fee p).writes=(write e a b w fee p).tape.length := by
  induction p with
  | empty=>exact ⟨rfl,rfl,rfl,rfl⟩
  | @push n p g ih=>
    refine ⟨?_,?_,?_,?_⟩
    · change Program.push _ _=Program.push _ _;rw [ih.1]
    · change (record a n).put _ _=(record a n).put _ _
      rw [ih.2.1];rfl
    · change (write e a b w fee p).reads+(record b n).size g=(record b n).size g+(BitStream.program (record b) n).size p
      rw [ih.2.2.1];omega
    · change (write e a b w fee p).writes+(record a n).size (replaceGate e w g)=
        ((record a n).put (replaceGate e w g) (write e a b w fee p).tape).length
      rw [Codec.length_put,ih.2.2.2];omega

theorem write_work {I J K:Type} [Zero K] [One K] (e:Constants K) (a:Codec I) (b:Codec J)
    (w:J→I⊕Bool) (fee:J→ℕ) (W Q:ℕ) (bounds:∀i,a.size i≤W) (fees:∀j,fee j≤Q)
    {n:ℕ} (p:Program (RawGate J) n) :
    (write e a b w fee p).writes≤(BitStream.program (record b) n).size p+n*(W+2*e.budget+3) ∧
    (write e a b w fee p).queries≤n*(Q+1) := by
  induction p with
  | empty=>simp [write,BitStream.program,Codec.via,Codec.unit]
  | @push n p g ih=>
    have h:=replacement_size e a b w W bounds g
    have q:lookupFee fee g≤Q:=by cases g <;> first | exact fees _ | exact Nat.zero_le _
    constructor
    · change _+_≤(record b n).size g+(BitStream.program (record b) n).size p+(n+1)*(W+2*e.budget+3)
      rw [Nat.add_mul];omega
    · change _+_+1≤(n+1)*(Q+1)
      rw [Nat.add_mul];omega
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.written
#print axioms Paper7.UniversalPhysical.write_work
