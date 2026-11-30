import Paper7.UniversalPhysicalSource

/-! Parsing generated arithmetic files only decodes finite opcodes and
addresses. A field constant remains an opaque bit list throughout. -/
namespace Paper7.UniversalPhysical.Reader
open SharedCircuit BitStream WeightedRaw.Reader PhysicalReader

def record {I:Type} (r:Tape→Run I) (n:ℕ) : Tape→Run (RawGate I n) :=
  via (either r (either (WeightedRaw.Reader.sequence bit)
    (either (pair (addr n) (addr n)) (either (pair (addr n) (addr n))
      (either (pair (addr n) (addr n)) (addr n)))))) (gateEquiv I n)

theorem record_bound {I:Type} (a:Codec I) (r:Tape→Run I) (C:ℕ)
    (good:Bound a r C) (n:ℕ) : Bound (UniversalPhysical.record a n) (record r n) (C+61) := by
  have bp:=pair_bound (address n) (address n) (addr n) (addr n) 5 5 (addr_bound n) (addr_bound n)
  have h:=via_bound _ _ (C+57+3) (gateEquiv I n)
    (either_bound _ _ _ _ C 57 good
      (either_bound _ _ _ _ 4 50 tape_bound
        (either_bound _ _ _ _ 12 35 bp
          (either_bound _ _ _ _ 12 20 bp (either_bound _ _ _ _ 12 5 bp (addr_bound n))))))
  convert h using 1

def file {I:Type} (r:Tape→Run I) : Tape→Run (BitStream.File (RawGate I)) :=
  PhysicalReader.dag (record r)

theorem file_bound {I:Type} (a:Codec I) (r:Tape→Run I) (C:ℕ)
    (good:Bound a r C) : Bound (UniversalPhysical.file a) (file r) (2*C+141) := by
  have h:=PhysicalReader.dag_bound (UniversalPhysical.record a) (record r) (C+61)
    (record_bound a r C good) (fun _ g=>record_positive a g)
  convert h using 1

def universalNames (s:ℕ) : Codec (UniversalExecution.Input s×Bool) :=
  ((address ((s+1)*UniversalCodec.width s+s)).via (SerializedBox.universalNames s)).pair Codec.flag

def universalNameRead (s:ℕ) : Tape→Run (UniversalExecution.Input s×Bool) :=
  pair (via (addr ((s+1)*UniversalCodec.width s+s)) (SerializedBox.universalNames s)) bit

theorem universalName_bound (s:ℕ) : Bound (universalNames s) (universalNameRead s) 9 :=
  pair_bound _ _ _ _ 6 1 (via_bound _ _ 5 _ (addr_bound _)) bit_bound

theorem arithmetic_original {s:ℕ} (q:BitStream.File (RawGate (UniversalExecution.Input s×Bool))) :
    (file (universalNameRead s) ((UniversalPhysical.file (universalNames s)).bits q)).1=some (q,[]) ∧
    (file (universalNameRead s) ((UniversalPhysical.file (universalNames s)).bits q)).2≤
      159*(((UniversalPhysical.file (universalNames s)).bits q).length+1)^2 := by
  let c:=UniversalPhysical.file (universalNames s)
  obtain ⟨t,ht,hb⟩:=file_bound (universalNames s) (universalNameRead s) 9
    (universalName_bound s) (c.bits q).length q [] (by rw [Codec.bit_length];simp [c])
  change file (universalNameRead s) (c.bits q)=_ at ht
  change _≤159*(c.size q+1)*((c.bits q).length+1) at hb
  rw [Codec.bit_length] at hb
  change _=some (q,[]) ∧ _≤159*((c.bits q).length+1)^2
  rw [ht,Codec.bit_length]
  exact ⟨rfl,by simpa [pow_two,Nat.mul_assoc] using hb⟩
end Paper7.UniversalPhysical.Reader
#print axioms Paper7.UniversalPhysical.Reader.arithmetic_original
