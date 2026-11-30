import Paper7.WilliamsIKWProtocolSampleSum
import Paper7.WilliamsIKWProtocolPrecision
import Paper7.NormalBarrierSparseWalshCITapeSignedResize
import Paper7.NormalBarrierSparseWalshCITapeMeasureBank

/-! Every alleged short word denotes an integer, including the positive
half-modulus endpoint. Physical extension preserves that integer. Equality
tests on the separately bounded large registers are exact over the integers. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.WordBits
open NativeBinary NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers NativeValueOracle
open NormalBarrier.SparseWalshCI CircuitLanguages ReductionLanguages
def digit (w : ℕ) (z : ℤ) (i : Fin w) : Bool := (encode w (z:FinitePrecision.Word w))[i.val]?.getD false
theorem digits (w : ℕ) (z : ℤ) : List.ofFn (digit w z)=encode w (z:FinitePrecision.Word w) := by
  apply List.ext_getElem (by rw [List.length_ofFn,encode_length]);intro j hj hk
  rw [List.getElem_ofFn];change (encode w (z:FinitePrecision.Word w))[j]?.getD false=_
  rw [List.getElem?_eq_getElem hk];rfl
def word (f : Fin w→Bool) : FinitePrecision.Word w := FiniteThreshold.number (fun j=>f j.rev)
def integer (f : Fin w→Bool) : ℤ := (word f).valMinAbs
theorem original (f : Fin w→Bool) : encode w (integer f:FinitePrecision.Word w)=List.ofFn f := by
  rw [integer,ZMod.coe_valMinAbs];unfold word
  let rev:=fun j:Fin w=>f j.rev
  have small:=FiniteThreshold.number_lt rev
  rw [←WilliamsTableau.Fields.big w (FiniteThreshold.number rev) small]
  have recovery : FiniteThreshold.digits w (FiniteThreshold.number rev)=rev :=
    FiniteThreshold.number_injective w (FiniteThreshold.number_digits w _ small)
  rw [CircuitEncoding.Code.field,recovery,NativePublicBinary.reverse_ofFn]
  simp only [rev,Fin.rev_rev]
theorem bounded (f:Fin w→Bool) : Precision.Fits (integer f) w :=
  (ZMod.natAbs_valMinAbs_le (word f)).trans (Nat.div_le_self ..)
theorem exact_ (h:ℕ) (z:ℤ) (small:Precision.Fits z h) : integer (digit (h+2) z)=z := by
  have eq_ := (original (digit (h+2) z)).trans (digits _ _)
  have val:=congrArg ZMod.valMinAbs (SignedTape.word_injective (h+2) eq_)
  rw [integer,ZMod.coe_valMinAbs] at val
  have mag : |z|≤(2:ℤ)^h := by
    have cast_ : (z.natAbs:ℤ)≤((2^h:ℕ):ℤ) := by exact_mod_cast small
    simpa only [Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using cast_
  exact val.trans (TapeMeasure.signed_exact h z mag)
theorem same {a b:ℤ} (ha:Precision.Fits a h) (hb:Precision.Fits b h) :
    encode (h+2) (a:FinitePrecision.Word (h+2))=encode (h+2) (b:FinitePrecision.Word (h+2)) ↔ a=b := by
  constructor
  · intro eq_; rw [←exact_ h a ha,←exact_ h b hb]
    apply congrArg integer;apply List.ofFn_injective;rw [digits,digits,eq_]
  · rintro rfl; rfl

theorem extend_ {α:Type} {s:α→Files.Word} {m w:α→ℕ} (f:(x:α)→Fin (m x+1)→Bool)
    (short:N s m) (wide:N s w) (data_:Computes s (fun x=>List.ofFn (f x))) :
    Words.Out s w (fun x=>integer (f x)) := by
  apply SignedTape.resize short wide (data_.congr (fun x=>(original (f x)).symm))
  intro x;unfold integer;rw [ZMod.coe_valMinAbs]

theorem equal_ {α:Type} {s:α→Files.Word} {h:α→ℕ} {a b:α→ℤ}
    (left:Words.Out s (fun x=>h x+2) a) (right:Words.Out s (fun x=>h x+2) b)
    (ha:∀x,Precision.Fits (a x) (h x)) (hb:∀x,Precision.Fits (b x) (h x)) : SparseLogic.Test s (fun x=>a x=b x) := by
  apply (MeasurementVector.equal_ left right).congr;intro x;apply congrArg List.singleton
  exact Bool.eq_iff_iff.mpr ((iff_of_eq decide_eq_true_eq).trans ((same (ha x) (hb x)).trans SparseLogic.yes.symm))

theorem read {α:Type} {s:α→Files.Word} {w:α→ℕ} {z:α→ℤ} (i:(x:α)→Fin (w x))
    (raw:Words.Out s w z) (index:N s (fun x=>(i x).val)) : Computes s (fun x=>[digit (w x) (z x) (i x)]) :=
  FilterRank.bit_ s w (fun x=>digit (w x) (z x)) i (raw.congr (fun x=>(digits (w x) (z x)).symm)) index

theorem language {α:Type} {s:α→Files.Word} (p:α→Sample.Instance) (i:(x:α)→Fin (p x).W)
    (make:Computes s (Sample.Instance.file∘p)) (index:N s (fun x=>(i x).val))
    (room:∀x,(p x).k≤(s x).length+1) :
    ∃A : Language, WilliamsHierarchy.NE A ∧ ∀x,A (Fields.word (s x)) ↔
      digit (p x).W (total (Compact.expr (p x).q) (p x).pre (p x).k) (i x)=true := by
  let source_:=Exponential.padded s (Sample.Instance.k∘p)
  have raw:Computes source_ (s∘id):=(copy source_).computes.second
  have pad:Computes source_ (Sample.Instance.table∘p):=(copy source_).computes.first.both (raw.then_ make)
  have word_:=pad.then_ (Sample.Instance.evaluated.reindex p)
  have actual:=read i word_ (raw.then_ index)
  apply Exponential.by_table make.first room
  apply actual.congr;intro x;apply congrArg List.singleton
  exact Bool.eq_iff_iff.mpr SparseLogic.yes.symm
end Paper7.WilliamsIKW.SumCheck.WordBits
#print axioms Paper7.WilliamsIKW.SumCheck.WordBits.language
#print axioms Paper7.WilliamsIKW.SumCheck.WordBits.extend_
#print axioms Paper7.WilliamsIKW.SumCheck.WordBits.equal_
