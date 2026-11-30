import Paper7.NormalBarrierQuotientTranslatedTest
import Paper7.NormalBarrierQuotientMaskSearch

/-! From the circuit header, the selected B, and an arbitrary ambient
shift, search the whole field for a matching translated slice. On a
surjective slice the returned physical word represents the correct
coordinate in the true quotient. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.ShiftSearch
open QuadraticVerifier RankReduction.Tape RankReduction.Physical.Walsh TraceSlices
open BinaryModulus.Physical BinaryModulus.Physical.Voting WalshTape WalshTape.SliceScore
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Task where
  ar : Archive
  b : ℕ
  shift : X ar.p.w
def deg (p : Task) := degree p.ar
def tag_ (p : Task) := Files.pair (ChooseSlice.hdr p.ar) (Files.pair (mask (deg p) p.b) (ShiftVector.bytes p.shift))
def instance_ (p : Task) (j : ℕ) : TranslatedTest.Task := ⟨p.ar,p.b,character (deg p) j,0,p.shift⟩
def test (p : Task) (j : ℕ) := TranslatedTest.verdict (instance_ p j)
def q (p : Task) := 2^deg p
def found (p : Task) := MaskSearch.prefix_ (test p) (q p)
def result_ (p : Task) := MaskSearch.record_ (deg p) (found p)
def witness (p : Task) := character (deg p) (found p).index

theorem denotes (p : Task) (j : ℕ) :
    test p j=true ↔ matched (FieldOrder.predicate p.ar.p) (TranslatedPoint.T p.ar p.b) p.shift (character (deg p) j) := by
  rw [test,TranslatedTest.iff_all]
  simp only [instance_,TranslatedTest.leftValue,TranslatedTest.rightValue,add_zero,matched]

theorem correct (p : Task) (onto : Function.Surjective (signature (FieldOrder.predicate p.ar.p) (TranslatedPoint.T p.ar p.b))) :
    (found p).yes=true ∧ (found p).index<q p ∧
      signature (FieldOrder.predicate p.ar.p) (TranslatedPoint.T p.ar p.b) (witness p)=quotient (FieldOrder.predicate p.ar.p) p.shift := by
  obtain ⟨v,eq_⟩ := onto (quotient (FieldOrder.predicate p.ar.p) p.shift)
  obtain ⟨i,rep⟩ := (enumerate (deg p)).surjective v
  have eqv : character (deg p) i.val=v := rep
  have ok : test p i.val=true := (denotes p i.val).mpr ((matched_iff _ _ onto ..).mpr (eqv ▸ eq_))
  have got : (found p).yes=true := (MaskSearch.good (test p) (q p)).mpr ⟨i.val,i.isLt,ok⟩
  have hit := MaskSearch.correct (test p) (q p) got
  exact ⟨got,hit.1,(matched_iff _ _ onto ..).mp ((denotes ..).mp hit.2)⟩

theorem fields {α : Type} {s : α→Word} (p : α→Task) (input : Prints s (tag_∘p)) :
    Prints s (fun x=>ChooseSlice.hdr (p x).ar) ∧ Prints s (fun x=>mask (deg (p x)) (p x).b) ∧
      Prints s (fun x=>ShiftVector.bytes (p x).shift) := by
  let op := fun x=>ChooseSlice.hdr (p x).ar
  let b := fun x=>mask (deg (p x)) (p x).b
  let y := fun x=>ShiftVector.bytes (p x).shift
  let rest := fun x=>Files.pair (b x) (y x)
  have pair := input.then_ (snd_ op rest)
  exact ⟨input.then_ (fst_ op rest),pair.then_ (fst_ b y),pair.then_ (snd_ b y)⟩

theorem file : TraceClock.Runs tag_ result_ (fun p=>q p*q p) := by
  let s := MaskSearch.query tag_ deg
  let job := fun x : MaskSearch.Job deg => instance_ x.1 x.2.val
  let base := fun x : MaskSearch.Job deg=>tag_ x.1
  let key := fun x : MaskSearch.Job deg=>mask (deg x.1) x.2.val
  have orig := fst_ base key
  obtain ⟨hdr,b,y⟩ := fields Sigma.fst orig
  have k := snd_ base key
  have delta := k.congr (fun x=>(ShiftVector.digits (deg x.1) x.2.val).symm)
  have wid := y.length_.congr (fun x=>congrArg tally (ShiftVector.size x.1.shift))
  have zero := (Slice.zeros wid).congr (fun x=>by
    change mask x.1.ar.p.w 0=ShiftVector.bytes (0:X x.1.ar.p.w)
    rw [←ShiftVector.digits];apply congrArg ShiftVector.bytes;funext i;simp [character])
  have make : Prints s (TranslatedTest.tag_∘job) := hdr.both (b.both (delta.both (zero.both y)))
  obtain ⟨D,o,A,e,run_⟩ := TranslatedTest.file
  let answer := fun x : MaskSearch.Job deg=>[test x.1 x.2.val]
  have kernel : TraceClock.Runs (TranslatedTest.tag_∘job) answer (fun x=>q x.1) :=
    ⟨D,o,A,e,fun x=>run_ (job x)⟩
  have inner : TraceClock.Runs s answer (fun x=>q x.1) :=
    TraceClock.around (fun x=>Nat.two_pow_pos _) make kernel (fst_ answer s) 1 0 (by intro x;simp [answer])
  have w := (fields id (copy tag_)).2.1.length_.congr (fun p=>congrArg tally (NativeDfsLeaf.MaskFile.size ..))
  exact MaskSearch.file tag_ deg test q (fun p=>Nat.two_pow_pos _) w inner

end Paper7.NormalBarrier.QuotientRecovery.ShiftSearch

#print axioms Paper7.NormalBarrier.QuotientRecovery.ShiftSearch.correct
#print axioms Paper7.NormalBarrier.QuotientRecovery.ShiftSearch.file
