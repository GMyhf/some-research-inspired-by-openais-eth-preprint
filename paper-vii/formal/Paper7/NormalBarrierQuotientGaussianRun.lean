import Paper7.NormalBarrierQuotientGaussianInsert
import Paper7.NormalBarrierQuotientGaussianGeometry
import Paper7.NormalBarrierQuotientMachineComposition

/-! A real scan of all circuit frequencies performs Gaussian elimination
on the live, short pivot list. The large spectral bitmap for one address
is discarded before the scan moves to the next address. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Gaussian
open QuadraticVerifier BinaryBasis RankReduction.Tape BinaryModulus.Physical BinaryModulus.Physical.Voting SliceScore
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Case where
  ar : Archive
  b : ℕ
def k_ (p : Case) := degree p.ar
def q (p : Case) := 2^k_ p
def src_ (p : Case) := SliceScore.src p.ar p.b
def fn_ (p : Case) := Coordinates.form_ p.ar.p p.b
def pivots (p : Case) (j : ℕ) := PivotRows.listing (accumulated (fn_ p) j)
def st (p : Case) (j : ℕ) := Files.pair (src_ p) (Files.pair (mask (k_ p) j) (pivots p j))
abbrev Job := Σp,Fin (q p)
def from_ := TraceClock.from_ q st
def into := TraceClock.into q st
def request_ (p : Job) : SpectralBit.Task := ⟨p.1.ar,p.1.b,p.2⟩
def cursor_ (p : Job) := mask (k_ p.1) p.2.val
def current (p : Job) := pivots p.1 p.2.val
def resp (p : Job) := [on (fn_ p.1) p.2.val]
def ctx (p : Job) := Files.pair (resp p) (from_ p)

theorem fields : Prints from_ (src_∘Sigma.fst) ∧ Prints from_ cursor_ ∧ Prints from_ current := by
  let base:=src_∘Sigma.fst (β:=fun p=>Fin (q p))
  let sub:=fun p=>Files.pair (cursor_ p) (current p)
  have skip:=dropOne (fun _:Job=>false) (fun p=>st p.1 p.2.val)
  have tail_:=skip.then_ (snd_ base sub)
  exact ⟨skip.then_ (fst_ base sub),tail_.then_ (fst_ cursor_ current),tail_.then_ (snd_ cursor_ current)⟩

theorem choose {α : Type} {s : α→Word} {b : α→Bool} {yes no : α→Word}
    (flag : Computes s (fun x=>[b x])) (hit : Computes s yes) (miss : Computes s no) :
    Computes s (fun x=>if b x then yes x else no x) := by
  let bits:=fun x=>[b x]
  let yz:=fun x=>Files.pair (yes x) (no x)
  let input:=fun x=>Files.pair (bits x) (yz x)
  have tail_ : Prints input yz := snd_ bits yz
  exact (flag.both (hit.both miss)).then_ (NativeDfsLeaf.MaskFile.choose (fst_ bits yz) tail_.first tail_.second).computes

set_option maxHeartbeats 1000000 in
theorem update : Computes ctx into := by
  let done_:=fun p : Job=>decide (p.2.val+1=q p.1)
  let next_:=fun p : Job=>mask (k_ p.1) (p.2.val+1)
  let job:=fun p : Job=>(⟨k_ p.1,accumulated (fn_ p.1) p.2.val,frequency (k_ p.1) p.2.val⟩:GaussianInsert.Task)
  have got:=fst_ resp from_
  have prev:=snd_ resp from_
  have idx:=prev.then_ fields.2.1
  have natural := idx.congr (fun p=>(ShiftVector.digits ..).symm)
  have row_ : Prints ctx (fun p=>PivotRows.row (frequency (k_ p.1) p.2.val)) := (WordRows.reverse_vector natural).congr
    (fun p=>by unfold PivotRows.row frequency;rw [show BinaryBasis.entry (packed (Coordinates.big (k_ p.1) p.2.val))=_ from funext (entry_packed _)];rfl)
  have old:=prev.then_ fields.2.2
  have ask : Prints ctx (GaussianInsert.tag_∘job) := old.both row_
  have plus := ask.computes.then_ (GaussianInsert.file.reindex job)
  have updated : Computes ctx (fun p=>pivots p.1 (p.2.val+1)) :=
    (choose got.computes plus old.computes).congr (by
      intro p;unfold pivots accumulated;cases eq_:on (fn_ p.1) p.2.val <;>rfl)
  have moving : Prints ctx (fun p=>done_ p::next_ p) :=
    idx.then_ (advanced.reindex (fun p : Job=>(⟨k_ p.1,p.2.val,p.2.isLt⟩:Cursor)))
  have advance:=moving.then_ (dropOne done_ next_)
  exact (moving.then_ (takeBit done_ next_)).computes.append ((prev.then_ fields.1).computes.both (advance.computes.both updated))

theorem worker : ScaledRounds.Runs from_ into (q∘Sigma.fst) (q∘Sigma.fst) := by
  let size:=q∘Sigma.fst (β:=fun p=>Fin (q p))
  have asking : Prints from_ (SpectralBit.tag_∘request_) := fields.1.both fields.2.1
  obtain ⟨D,o,A,e,query⟩ := SpectralBit.query
  have oracle_ : ScaledRounds.Runs (SpectralBit.tag_∘request_) resp size size := ⟨D,o,A,e,fun p=>query (request_ p)⟩
  have positive (p : Job) : 0<size p := Nat.two_pow_pos _
  have middle : ScaledRounds.Runs from_ ctx size size := ScaledRounds.around positive positive asking oracle_ (copy ctx) 1 0 (by intro p;simp [resp])
  apply ScaledRounds.after_poly middle update positive positive 4 1
  intro p;simp only [ctx,NativeDfsLeaf.Product.pair_size,resp,List.length_singleton,pow_one];omega

theorem work : ScaledRounds.Runs src_ (fun p=>PivotRows.listing (basis_ (fn_ p))) (fun p=>q p*q p) q := by
  have width : Prints src_ (fun p=>tally (k_ p)) := Slice.dimensions.reindex (fun p : Case=>slice_ p.ar.p p.b)
  have init : Prints src_ (fun p=>st p 0) := (copy src_).both ((Slice.zeros width).both (constant src_ []))
  let addr:=fun p=>mask (k_ p) (q p)
  let value:=fun p=>pivots p (q p)
  have finish : Prints (fun p=>st p (q p)) value := (snd_ src_ (fun p=>Files.pair (addr p) (value p))).then_ (snd_ addr value)
  apply ScaledRounds.repeated src_ _ q q q st (fun _=>Nat.two_pow_pos _) (fun _=>Nat.two_pow_pos _) (fun _=>Nat.two_pow_pos _) 20 2 _ init finish worker
  intro p j _
  have dsmall : k_ p≤(src_ p).length := Slice.degree_le (slice_ p.ar.p p.b)
  have rows_:=small (fn_ p) j
  change (accumulated (fn_ p) j).length≤k_ p at rows_
  simp only [st,pivots,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.MaskFile.size,PivotRows.list_size]
  change 2*(src_ p).length+(2*k_ p+(6*k_ p+3)*(accumulated (fn_ p) j).length+1)+1≤_
  have bound := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 6 dsmall) 3) (rows_.trans dsmall)
  nlinarith

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Gaussian
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Gaussian.work

