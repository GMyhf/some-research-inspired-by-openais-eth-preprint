import Paper7.UniversalPhysicalFiles
import Paper7.PhysicalReaderPrograms

/-! The source file declares every marked input, including unused inputs.
Its unary declaration list prevents an exponentially large hidden input
alphabet. The remaining gate count and all true predecessor indices are
binary, and the parser checks each index against its actual stage. -/
namespace Paper7.UniversalPhysical
open SharedCircuit BitStream WeightedRaw.Reader

def unaryNat : Codec ℕ where
  put:=BitStream.unary
  parse:=readUnary
  size:=fun n=>n+1
  parse_put:=unary_inverse
  length_put:=unary_length

def sourceEquiv : Source ≃ ((m:ℕ)×BitStream.File (BoolGate (Fin m))) where
  toFun:=fun p=>⟨p.inputs,p.gates,p.body,p.output⟩
  invFun:=fun ⟨m,n,p,o⟩=>⟨m,n,p,o⟩
  left_inv:=fun _=>rfl
  right_inv:=fun _=>rfl

def sourceFile : Codec Source :=
  (unaryNat.sigma (fun m=>BitStream.dag (nandRecord (address m)))).via sourceEquiv

theorem source_parsed (p:Source) : sourceFile.parse (sourceFile.bits p)=some (p,[]) := sourceFile.parse_bits p

theorem source_lower (p:Source) : p.size≤(sourceFile.bits p).length := by
  rw [Codec.bit_length]
  have lower {m n:ℕ} (q:Program (BoolGate (Fin m)) n) : n≤(BitStream.program (nandRecord (address m)) n).size q:=by
    induction q with
    | empty=>exact le_rfl
    | @push n q g ih=>
      have h:1≤(nandRecord (address m) n).size g:=by cases g <;> simp [nandRecord,Codec.via,nandEquiv,Codec.either,Codec.pair,Codec.flag,address]
      change n+1≤(nandRecord (address m) n).size g+(BitStream.program (nandRecord (address m)) n).size q
      omega
  have h:=lower p.body
  change p.gates+p.inputs+1≤p.inputs+1+
    (2*addressWidth (p.gates+1)+1+
      ((BitStream.program (nandRecord (address p.inputs)) p.gates).size p.body+addressWidth p.gates))
  omega

namespace Reader
open PhysicalReader
def nand (m n:ℕ) : Tape→Run (BoolGate (Fin m) n) :=
  via (either bit (either (addr m) (pair (addr n) (addr n)))) (nandEquiv (Fin m) n)

theorem nand_bound (m n:ℕ) : Bound (nandRecord (address m) n) (nand m n) 25 := by
  exact via_bound _ _ 24 _ (either_bound _ _ _ _ 1 20 bit_bound
    (either_bound _ _ _ _ 5 12 (addr_bound m)
      (pair_bound _ _ _ _ 5 5 (addr_bound n) (addr_bound n))))

theorem nand_positive (m n:ℕ) (g:BoolGate (Fin m) n) : 1≤(nandRecord (address m) n).size g := by
  cases g <;> simp [nandRecord,Codec.via,nandEquiv,Codec.either,Codec.pair,Codec.flag,address]

def source : Tape→Run Source :=
  via (sigma WeightedRaw.Reader.unary (fun m=>PhysicalReader.dag (nand m))) sourceEquiv

theorem source_bound : Bound sourceFile source 75 := by
  have un:Bound unaryNat WeightedRaw.Reader.unary 3:=by
    intro N n tail _
    exact ⟨_,unary_ok n tail,by change 3*n+1≤3*(n+1+1)*(N+1);nlinarith⟩
  apply via_bound _ _ 74 _
  exact sigma_bound _ _ _ _ 3 69 un (fun m=>PhysicalReader.dag_bound _ _ 25 (nand_bound m) (nand_positive m))

theorem source_original (p:Source) :
    (source (sourceFile.bits p)).1=some (p,[]) ∧
    (source (sourceFile.bits p)).2≤75*((sourceFile.bits p).length+1)^2 := by
  obtain ⟨t,ht,hb⟩:=source_bound (sourceFile.bits p).length p [] (by rw [Codec.bit_length];simp)
  change source (sourceFile.bits p)=_ at ht
  rw [Codec.bit_length] at hb
  rw [ht,Codec.bit_length]
  exact ⟨rfl,by simpa [pow_two,Nat.mul_assoc] using hb⟩
end Reader
end Paper7.UniversalPhysical
#print axioms Paper7.UniversalPhysical.Reader.source_original
