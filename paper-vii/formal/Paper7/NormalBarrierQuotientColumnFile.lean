import Paper7.NormalBarrierQuotientRecoveredOutput
import Paper7.NormalBarrierQuotientWorkingFile

/-! One original coordinate is turned into its actual minimum-quotient
matrix column by the translated-slice search and the recorded Gaussian
matrix. The ordinary query uses only a unary column index and work file. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.ScaledRounds
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ofTrace {α : Type} {s y : α→Word} {f : α→ℕ} (p : TraceClock.Runs s y f) : Runs s y f (fun _=>1) := by
  obtain ⟨D,o,A,e,go⟩ := p;exact ⟨D,o,A,e,fun x=>by simpa only [Nat.one_mul] using go x⟩
theorem toTrace {α : Type} {s y : α→Word} {f : α→ℕ} (p : Runs s y f (fun _=>1)) : TraceClock.Runs s y f := by
  obtain ⟨D,o,A,e,go⟩ := p;exact ⟨D,o,A,e,fun x=>by simpa only [Nat.one_mul] using go x⟩
theorem absorb {α : Type} {s y : α→Word} {a f : α→ℕ} (p : TraceClock.Runs s y (fun x=>a x*f x))
    (bound : ∀x,a x≤(s x).length+1) : TraceClock.Runs s y f := by
  obtain ⟨D,o,A,e,go⟩:=p;refine ⟨D,o,A,e+1,?_⟩;intro x
  let n:=(s x).length
  obtain ⟨t,ct,ok⟩:=go x
  have cost:a x*f x*(A*(n+1)^e)≤f x*(A*(n+1)^(e+1)) := calc
    _ ≤ (n+1)*f x*(A*(n+1)^e) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bound x))
    _ = _ := by rw [pow_succ];ring
  exact ⟨t,ct.trans cost,space_mono ok (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))⟩
end Paper7.NormalBarrier.QuotientRecovery.ScaledRounds

namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Column
open QuadraticVerifier BinaryBasis RankReduction.Tape BinaryModulus.Physical BinaryModulus.Physical.Voting Gaussian
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.MaskFile CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

abbrev Job := Σ p : Case,Fin p.ar.p.w
def base (p : Job) := Working.file_ p.1
def idx (p : Job) := tally p.2.val
def src (p : Job) := Files.pair (base p) (idx p)
def job (p : Job) := Recovered.task p.1 p.2
def answer (p : Job) := ShiftSearch.result_ (job p)
def context (p : Job) := Files.pair (answer p) (src p)
def value (p : Job) := ShiftVector.bytes (Recovered.col p.1 p.2)
def cost (p : Job) := q p.1*q p.1

theorem request_ : Prints src (ShiftSearch.tag_∘job) := by
  let p:=Sigma.fst (β:=fun p : Case=>Fin p.ar.p.w)
  let op:=Working.compact∘p
  let r:=Working.rows_∘p
  have whole:=fst_ base idx
  have arg : Prints src op := whole.then_ (fst_ op r)
  obtain ⟨h,b,w,_⟩:=Working.fields p arg
  have unit_:=WordRows.unit_file (fun x : Job=>x.2) w (snd_ base idx)
  exact h.both (b.both unit_)

theorem post : Computes context value := by
  let inp:=snd_ answer src
  let flag:=fun p : Job=>(ShiftSearch.found (job p)).yes
  let j:=fun p : Job=>(ShiftSearch.found (job p)).index
  let bits:=fun p : Job=>mask (k_ p.1) (j p)
  have offset : Prints context bits := (fst_ answer src).then_ (dropOne flag bits)
  have operand := WordRows.reverse_vector (offset.congr (fun p=>(ShiftVector.digits ..).symm))
  let rows_:=fun p : Job=>Working.rows_ p.1
  let op:=fun p : Job=>Working.compact p.1
  have pivots := (inp.then_ (fst_ base idx)).then_ (snd_ op rows_)
  let instance_:=fun p : Job=>(⟨k_ p.1,Recovered.ls p.1,Recovered.rep p.1 p.2⟩:MatrixApply.Task)
  have task : Prints context (MatrixApply.tag_∘instance_) := pivots.both operand
  exact task.computes.then_ (MatrixApply.file.reindex instance_)

theorem file : TraceClock.Runs src value cost := by
  have pos (p : Job) : 0<cost p := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  obtain ⟨D,o,A,e,go⟩:=ShiftSearch.file
  have raw : TraceClock.Runs (ShiftSearch.tag_∘job) answer cost := ⟨D,o,A,e,fun p=>go (job p)⟩
  have small (p : Job) : (answer p).length≤2*((src p).length+1)^1 := by
    have dx:=Working.k_le p.1
    change (MaskSearch.record_ (k_ p.1) _).length≤2*((Files.pair (Files.pair (Working.compact p.1) _) _).length+1)^1
    simp only [MaskSearch.record_,List.length_cons,NativeDfsLeaf.MaskFile.size,NativeDfsLeaf.Product.pair_size,pow_one];omega
  have stage : TraceClock.Runs src context cost := TraceClock.around pos request_ raw (copy context) 2 1 small
  apply ScaledRounds.toTrace (ScaledRounds.after_poly (ScaledRounds.ofTrace stage) post pos (fun _=>Nat.zero_lt_one) 8 1 _)
  intro p;have len:=small p;simp only [context,NativeDfsLeaf.Product.pair_size,pow_one] at *;omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Column
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Column.file

