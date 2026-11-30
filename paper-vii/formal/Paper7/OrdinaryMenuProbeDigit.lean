import Paper7.NativeValueCountFP
import Paper7.AlgebraPermissionExposedParameterField
import Paper7.NativeDfsNumberedField
import Paper7.WordClassPhysicalLists

/-! Read the exact public bit index from a returned binary count. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded.Ask
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical MainUniform.Numbers
open NativePublicNumbers CircuitEncoding.Code CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
theorem suffix {X:Type} (s:X→Files.Word)(z j:X→ℕ)(num:Prints s (fun p=>Fields.natField (z p)))
    (index:Num s j):Flag s (fun p=>(z p).testBit (j p)):=by
  let bits:=fun p=>field (Fields.width (z p)) (z p)
  let idx:=fun p=>field (j p) (j p)
  have raw_:Prints s (fun p=>pair (bits p) []):=by
    apply num.congr;intro p;simp only [bits,Fields.natField,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_nil,field_length]
  have ix:Prints s idx:=binaryId s j j index index (fun _=>Nat.lt_two_pow_self)
  let data:=fun p=>(idx p,bits p)
  apply ((ix.both raw_.first).then_ (BinaryIndex.verdict.reindex data)).congr
  intro p;apply congrArg (fun b:Bool=>[b]);apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq];apply (RawCount.position (idx p) (z p)).trans
  rw [show BinaryIndex.value (idx p)=j p from BinaryIndex.field_val _ _ Nat.lt_two_pow_self]
end Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded.Ask
#print axioms Paper7.OrdinaryMenuPublic.LiteralFiles.Layout.Native.Bounded.Ask.suffix
