import Paper7.NormalBarrierSparseWalshCITapeLabeledBank
import Paper7.MainUniformSignedLiteral

/-! Binary width conversion for the short Walsh records includes the
positive half-modulus. Other signed values use the ordinary sign
extension routine. All widths and exponents are read as short fields. -/
namespace Paper7.NormalBarrier.SparseWalshCI.SignedTape
open NativeDfsControl NativeDfsControl.Files NativeBinary MainUniform MainUniform.Numbers
theorem power {α:Type} {s:α→Word} {w k:α→ℕ} (width:N s w) (exponent:N s k):
    Words.Out s w (fun a=>(2:ℤ)^(k a)) := by
  let src:=fun z:Σx,Fin (w x)=>Files.pair (s z.1) (tally z.2.val)
  have n:N src (fun z=>z.2.val):=(copy src).computes.second
  have e:N src (k∘Sigma.fst):=(copy src).computes.first.then_ (exponent.reindex Sigma.fst)
  have bits:=TapeSeed.collect_bits s w (fun x j=>decide (k x=j.val)) width (equals e n)
  apply bits.congr;intro x
  have cast_: (((2:ℤ)^(k x):ℤ):FinitePrecision.Word (w x))=((2^(k x):ℕ):FinitePrecision.Word (w x)):=by push_cast;rfl
  rw [cast_,encode_cast,low_digits];apply congrArg List.ofFn;funext j
  simp [Nat.testBit_two_pow,eq_comm]

theorem word_injective (w:ℕ):Function.Injective (encode w) := by
  intro x y h
  have e:=MeasurementVector.bitword_injective (w:=w) ⟨x.val,ZMod.val_lt x⟩ ⟨y.val,ZMod.val_lt y⟩ (by
    change encode w (x.val:FinitePrecision.Word w)=encode w (y.val:FinitePrecision.Word w)
    simpa only [ZMod.natCast_zmod_val] using h)
  exact ZMod.val_injective _ (congrArg Fin.val e)

theorem region (k:ℕ) (z:ℤ) (valid:(z:FinitePrecision.Word (k+1)).valMinAbs=z):
    -(2:ℤ)^k<z ∧ z≤2^k := by
  have bound:=((ZMod.valMinAbs_spec (z:FinitePrecision.Word (k+1)) z).mp valid).2
  change -((2^(k+1):ℕ):ℤ)<z*2 ∧ z*2≤((2^(k+1):ℕ):ℤ) at bound
  rw [show ((2^(k+1):ℕ):ℤ)=(2:ℤ)^k*2 by push_cast;ring] at bound;omega
theorem half (k:ℕ):(((2:ℤ)^k:ℤ):FinitePrecision.Word (k+1)).valMinAbs=2^k := by
  apply (ZMod.valMinAbs_spec _ _).2;refine ⟨rfl,?_⟩
  change -((2^(k+1):ℕ):ℤ)<(2:ℤ)^k*2 ∧ (2:ℤ)^k*2≤((2^(k+1):ℕ):ℤ)
  rw [show ((2^(k+1):ℕ):ℤ)=(2:ℤ)^k*2 by push_cast;ring]
  have pos:0<(2:ℤ)^k:=by positivity
  omega
theorem small_of_ne (k:ℕ) (z:ℤ) (valid:(z:FinitePrecision.Word (k+1)).valMinAbs=z) (ne:z≠2^k):
    2*z.natAbs<2^(k+1) := by
  obtain ⟨l,h⟩:=region k z valid
  have a:|z|<(2:ℤ)^k:=abs_lt.mpr ⟨l,lt_of_le_of_ne h ne⟩
  have cmp:(z.natAbs:ℤ)<((2^k:ℕ):ℤ):=by rw [Int.natCast_natAbs];exact_mod_cast a
  have n:z.natAbs<2^k:=by exact_mod_cast cmp
  rw [pow_succ];omega

theorem resize {α:Type} {s:α→Word} {k w:α→ℕ} {z:α→ℤ}
    (old:N s k) (out:N s w) (raw:Words.Out s (fun p=>k p+1) z)
    (valid:∀p,(z p:FinitePrecision.Word (k p+1)).valMinAbs=z p):Words.Out s w z := by
  let test:=fun p=>decide (z p=2^(k p))
  have top:=power (plus old (const s 1)) old
  have flag:Computes s (fun p=>[test p]):=by
    apply (MeasurementVector.equal_ raw top).congr
    intro a;apply congrArg List.singleton;apply Bool.eq_iff_iff.mpr;simp only [test,decide_eq_true_eq]
    constructor
    · intro eq_;have same:=congrArg ZMod.valMinAbs (word_injective (k a+1) eq_)
      rw [valid a,half] at same;exact same
    · intro same;rw [same]
  apply PermissionBridgeOrdinary.cases_file s _ test flag
  · let L:={p:α//test p=false}
    let q:L→α:=Subtype.val
    apply SignedLiteral.resize (fun x:L=>k (q x)+1) (w∘q) (z∘q) (fun _=>Nat.succ_pos _)
    · intro x;apply small_of_ne _ _ (valid (q x));exact of_decide_eq_false x.property
    · exact (plus old (const s 1)).reindex q
    · exact out.reindex q
    · exact raw.reindex q
  · let R:={p:α//test p=true}
    let q:R→α:=Subtype.val
    apply ((power out old).reindex q).congr
    intro x;have same:z (q x)=2^(k (q x)):=of_decide_eq_true x.property
    change encode (w (q x)) _=encode (w (q x)) (z (q x):FinitePrecision.Word (w (q x)));rw [same]

end Paper7.NormalBarrier.SparseWalshCI.SignedTape
#print axioms Paper7.NormalBarrier.SparseWalshCI.SignedTape.resize

