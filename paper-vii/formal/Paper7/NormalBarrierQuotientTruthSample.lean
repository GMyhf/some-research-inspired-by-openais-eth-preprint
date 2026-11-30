import Paper7.NormalBarrierQuotientRecoveredOutput
import Paper7.NormalBarrierQuotientWorkingFile

/-! A single quotient-table address is evaluated by physical binary back
substitution followed by a real trace-slice call to the original gate
interpreter. Arbitrary ambient arities and empty pivot tables are allowed. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.TruthSample
open QuadraticVerifier BinaryBasis RankReduction.Tape BinaryModulus.Physical BinaryModulus.Physical.Voting Gaussian
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Job := Case×ℕ
def tag_ (x : Job) := Files.pair (Working.file_ x.1) (mask (Recovered.d x.1) x.2)
def y (x : Job) := Coordinates.big (Recovered.d x.1) x.2
def point (x : Job) := Triangular.inverse (Recovered.ls x.1) (y x)
def actual (x : Job) := Coordinates.reverse_ (k_ x.1) (point x)
def result_ (p : Case) (j : ℕ) := Recovered.value p (Coordinates.big (Recovered.d p) j)

set_option maxHeartbeats 850000 in
theorem file : Computes tag_ (fun x=>[result_ x.1 x.2]) := by
  let op:=fun x : Job=>Working.compact x.1
  let piv:=fun x : Job=>Working.rows_ x.1
  let work:=fun x : Job=>Working.file_ x.1
  let addr:=fun x : Job=>mask (Recovered.d x.1) x.2
  have kept:=fst_ work addr
  have c:=kept.then_ (fst_ op piv)
  have rows:=kept.then_ (snd_ op piv)
  obtain ⟨h,b,w,k⟩:=Working.fields Prod.fst c
  have bits:=snd_ work addr
  have yword : Prints tag_ (fun x=>ShiftVector.bytes (y x)) := WordRows.reverse_vector (bits.congr (fun x=>(ShiftVector.digits ..).symm))
  let solve:=fun x : Job=>(⟨k_ x.1,Recovered.ls x.1,y x⟩:Triangular.Input)
  have req : Prints tag_ (Triangular.input∘solve) := k.both (rows.both yword)
  let pt:=fun x : Job=>ShiftVector.bytes (point x)
  have lex : Computes tag_ pt := req.computes.then_ (Triangular.file.reindex solve)
  have natpt : Computes tag_ (fun x=>ShiftVector.bytes (actual x)) := lex.then_ (WordRows.reverse_vector (copy pt)).computes
  have orig : Computes tag_ (fun x=>Files.pair (op x) (ShiftVector.bytes (actual x))) := c.computes.both natpt
  let sub:=fun x=>Files.pair (op x) (ShiftVector.bytes (actual x))
  have compact : Prints sub op := fst_ op (fun x=>ShiftVector.bytes (actual x))
  obtain ⟨hh,bb,ww,_⟩:=Working.fields Prod.fst compact
  have scalar:=snd_ op (fun x=>ShiftVector.bytes (actual x))
  have zero : Prints sub (fun x=>ShiftVector.bytes (0:X x.1.ar.p.w)) := (Slice.zeros ww).congr (by
    intro x;rw [←ShiftVector.digits];apply congrArg ShiftVector.bytes;funext i;simp [RankReduction.Physical.Walsh.character])
  have eval_ := TranslatedPoint.eval_ (fun x : Job=>x.1.ar) (fun x=>x.1.b) actual (fun x=>0) hh bb scalar zero
  exact (orig.then_ eval_.computes).congr (fun x=>by rw [add_zero];rfl)

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.TruthSample
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.TruthSample.file

