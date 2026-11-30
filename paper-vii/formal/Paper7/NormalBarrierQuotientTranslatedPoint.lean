import Paper7.NormalBarrierQuotientShiftVector

/-! Ordinary original-gate evaluation at F_B(A)+x. A is supplied by the
short field counter and x is an arbitrary ambient binary vector. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.TranslatedPoint
open QuadraticVerifier RankReduction.Tape BinaryBasis RankReduction.Physical.Walsh
open TraceSlices BinaryModulus BinaryModulus.Physical BinaryModulus.Physical.Voting
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile CircuitLanguages CircuitLanguages.Preparation
open WalshTape WalshTape.SliceScore

def T (a : Archive) (b : ℕ) : X (degree a)→ₗ[F]X a.p.w :=
  slice (FieldOrder.K a.p) (chart a.p.m) (FieldOrder.element a.p b)

theorem onto (a : Archive) (b : ℕ)
    (h : Function.Surjective (signature (FieldOrder.predicate a.p) (ChooseSlice.linear a b))) :
    Function.Surjective (signature (FieldOrder.predicate a.p) (T a b)) := by
  intro y
  obtain ⟨x,eq_⟩ := h y
  exact ⟨Coordinates.reverse_ (degree a) x,eq_⟩

def point (a : Archive) (b : ℕ) (v : X (degree a)) : Probe.Job :=
  ⟨a.p.d,a.p.w,a.p.m,ModulusScan.digits (degree a) b,packed v⟩

theorem exact (a : Archive) (b : ℕ) (v : X (degree a)) :
    Probe.answer (point a b v)=ShiftVector.bytes (T a b v) := by
  apply congrArg List.ofFn;funext i
  change bit (Algebra.trace F (FieldOrder.K a.p) (decode a.p.m (packed v)*decode a.p.m (ModulusScan.digits (degree a) b)^i.val)) = _
  have encode (u : X (degree a)) : decode a.p.m (packed u)=chart a.p.m u := by
    rw [←chart_word,show BinaryBasis.entry (packed u)=u from funext (entry_packed u)]
  rw [encode v,ModulusScan.digits,encode];rfl

theorem eval_ {α : Type} {s : α→Word} (a : α→Archive) (b : α→ℕ) (v : (x : α)→X (degree (a x)))
    (shift : (x : α)→X (a x).p.w) (header : Prints s (fun x=>ChooseSlice.hdr (a x)))
    (bfile : Prints s (fun x=>mask (degree (a x)) (b x))) (pointFile : Prints s (fun x=>ShiftVector.bytes (v x)))
    (shiftFile : Prints s (fun x=>ShiftVector.bytes (shift x))) :
    Prints s (fun x=>[FieldOrder.predicate (a x).p (T (a x) (b x) (v x)+shift x)]) := by
  let circuit := fun x=>ExplicitFile.word (a x).p.C
  let w := fun x=>tally (a x).p.w
  let m := fun x=>RawTape.bits (a x).p.m
  let detail := fun x=>Files.pair (w x) (m x)
  let job := fun x=>point (a x) (b x) (v x)
  have code := header.then_ (fst_ circuit detail)
  have rest := header.then_ (snd_ circuit detail)
  have mod_ := rest.then_ (snd_ w m)
  have width := rest.then_ (fst_ w m)
  have num : Prints s (fun x=>tally (degree (a x))) := mod_.length_.congr (fun x=>congrArg tally (RawTape.bits_length ..))
  have bs : Prints s (fun x=>RawTape.bits (ModulusScan.digits (degree (a x)) (b x))) :=
    bfile.congr (fun x=>(ModulusScan.Search.packed_bits ..).symm)
  have vs : Prints s (fun x=>RawTape.bits (packed (v x))) := pointFile.congr (fun x=>(ShiftVector.packed_bits _).symm)
  have knobs (i : Fin 2) : Prints s (fun x=>tally (Probe.v (job x) i)) := by
    fin_cases i
    · exact num
    · exact width
  have req : Prints s (fun x=>Probe.source (job x)) :=
    Files.frame s (by decide : 2≤252) (fun x=>Probe.v (job x)) (fun x=>Probe.payload (job x)) knobs
      (mod_.append (bs.append vs))
  have pts : Prints s (fun x=>ShiftVector.bytes (T (a x) (b x) (v x))) :=
    (req.then_ (Probe.printed.reindex job)).congr (fun x=>exact (a x) (b x) (v x))
  have vec := ShiftVector.add pts shiftFile
  exact (code.both vec).then_ (Predicate.original.reindex (fun x=>
    (⟨(a x).p.w,(a x).p.C,fun i=>bit ((T (a x) (b x) (v x)+shift x) i)⟩ : Predicate.Evaluation)))

end Paper7.NormalBarrier.QuotientRecovery.TranslatedPoint

#print axioms Paper7.NormalBarrier.QuotientRecovery.TranslatedPoint.eval_
