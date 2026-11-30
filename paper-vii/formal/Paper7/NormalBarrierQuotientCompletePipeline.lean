import Paper7.NormalBarrierQuotientColumnMatrix
import Paper7.NormalBarrierQuotientTruthTable
import Paper7.NormalBarrierQuotientPairLong

/-! From the selected physical basis, construct the entire matrix,
enumerate every quotient bit, and return the nested standard output
file. The large truth table is assembled only after the short matrix
and pivot work files have been computed. -/
noncomputable section
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Complete
open QuadraticVerifier BinaryModulus.Physical Gaussian NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def selected (p : Column.Positive) := Working.compact p.val
def data_ (p : Column.Positive) := QuotientFile.encode (Recovered.data p.val)
def q_ (p : Column.Positive) := q p.val

theorem recorded (p : Column.Positive) : (Column.after_ p).length≤5*((Column.head_ p).length+1)^2 := by
  have cols:=(Column.num p (Column.wide p) le_rfl)
  rw [Column.final_value] at cols
  have k:=Column.widths p
  have rk:=small (fn_ p.val) (q p.val);change Recovered.d p.val≤k_ p.val at rk
  have cap:=Nat.mul_le_mul k.1 (rk.trans k.2)
  change (Files.pair (Column.head_ p) (Column.matrixFile p)).length≤_
  rw [NativeDfsLeaf.Product.pair_size,cols];nlinarith

theorem terminal : ScaledRounds.Runs Column.after_ data_ (fun p=>q_ p*q_ p) q_ := by
  let t:=fun p : Column.Positive=>TruthTable.rounds p.val
  let value:=fun p : Column.Positive=>(Recovered.data p.val).truth.toList
  let rank_:=fun p : Column.Positive=>tally (Recovered.d p.val)
  let matrix_:=Column.matrixFile
  have near : Prints Column.after_ Column.head_ := fst_ Column.head_ matrix_
  have value_ : ScaledRounds.Runs Column.head_ value t t := by
    obtain ⟨D,o,A,e,go⟩:=TruthTable.from_work;exact ⟨D,o,A,e,fun p=>go p.val⟩
  have pos (p : Column.Positive) : 0<t p := Nat.two_pow_pos _
  have bits:=ScaledRounds.before_poly near.computes value_ pos pos
  have matrixp : Computes Column.after_ matrix_ := (snd_ Column.head_ matrix_).computes
  have rankp : Computes Column.after_ rank_ := near.computes.then_ (Working.rank_.reindex Subtype.val)
  have both:=ScaledRounds.attach pos matrixp bits
  have output : ScaledRounds.Runs Column.after_ data_ t t := ScaledRounds.attach pos rankp both
  have qt (p : Column.Positive) : t p≤q_ p := Nat.pow_le_pow_right (by decide) (small (fn_ p.val) (q p.val))
  exact ScaledRounds.larger output (fun p=>(qt p).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) qt

theorem from_compact : ScaledRounds.Runs selected data_ (fun p=>q_ p*q_ p) q_ := by
  have pos (p : Column.Positive) : 0<q_ p*q_ p := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have room (p : Column.Positive) : 0<q_ p := Nat.two_pow_pos _
  have last_ := ScaledRounds.after_short Column.all_columns terminal pos room (fun _=>le_rfl) 5 2 recorded
  obtain ⟨D,o,A,e,gauss⟩:=Working.prepared
  have first : ScaledRounds.Runs selected Column.head_ (fun p=>q_ p*q_ p) q_ := ⟨D,o,A,e,fun p=>gauss p.val⟩
  exact ScaledRounds.compose first last_ pos (fun _=>le_rfl) (fun _=>le_rfl) (fun _=>le_rfl) (fun _=>le_rfl)
    14 2 (fun p=>Working.file_small p.val)

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Complete
#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Complete.from_compact

