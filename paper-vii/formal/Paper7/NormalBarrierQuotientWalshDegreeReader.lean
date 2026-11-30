import Paper7.NormalBarrierQuotientWalshHeader
import Paper7.NativeDfsFileCallback
import Paper7.CircuitLanguagePreparedTape

/-! Read the unary degree directly from a raw Walsh packet.  Cost depends
only on the short prefix; the remainder of the Boolean table is never
scanned by this stage. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.DegreeReader
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Relativized Counter WordSimulation.MultiTape NativeDfsControl

def scan : Code 0 2 := ⟨0,1,fun p f => if p=0 then
  if f.value then .move ⟨0,.right,fun _ => .stay,some true⟩ else .move ⟨1,.stay,fun _=>.stay,none⟩
  else .stop⟩
def device := warm (Piece.ofCode scan)
def port : Fin device.k := Counter.port 0
def row (j : ℕ) : Counter.State 0 2 := ⟨0,j,fun _=>0,Files.tally j⟩

theorem digit (k : ℕ) (xs : List Bool) (j : ℕ) (hj : j<k) :
    tick scan (Fields.word (Loader.packet k xs)) (fun _=>false) (row j)=row (j+1) := by
  have here := Loader.header_bit k xs j hj
  change RawWriter.sourceCell (Fields.word (Loader.packet k xs)) (j:ℤ) 0=true at here
  simp +decide [tick,scan,row,snapshot,here,edit,Move.int,Move.nat,displacement,Files.tally,List.replicate_succ]
  rfl

theorem prefix_ (k : ℕ) (xs : List Bool) (j : ℕ) (hj : j≤k) :
    steps scan (Fields.word (Loader.packet k xs)) (fun _=>false) (row 0) j=row j := by
  induction j with
  | zero => rfl
  | succ j ih => change tick scan _ _ (steps _ _ _ _ j)=_;rw [ih (by omega)];exact digit k xs j hj

theorem file (k : ℕ) (xs : List Bool) :
    ∃ t ≤ 2*k+5, FileCall.Returns device port (Fields.word (Loader.packet k xs)) (Fields.word (Files.tally k)) t (2*k+5) := by
  let x := Fields.word (Loader.packet k xs)
  let d : Data 0 := ⟨k,fun _=>0,Files.tally k⟩
  have last_ := Loader.delimiter k xs
  change RawWriter.sourceCell x (k:ℤ) 0=false at last_
  have finish : tick scan x (fun _=>false) (row k)=d.atPC 1 := by
    simp +decide [tick,scan,row,snapshot,last_,d,Data.atPC,edit,Move.int,Move.nat,displacement]
    simp [Counter.emit,Files.tally]
  have read_ : Runs (.ofCode scan) x (fun _=>false) Data.empty d (k+1) := by
    refine ⟨(1:Fin 2),k+1,le_rfl,?_,rfl⟩
    change tick scan x _ (steps scan x _ (row 0) k)=_
    rw [show steps scan x _ (row 0) k=row k from prefix_ k xs k le_rfl];exact finish
  obtain ⟨t,ht,term,home,output⟩ := warmed read_
  change t≤k+1+(Files.tally k).length+4 at ht
  rw [show (Files.tally k).length=k from List.length_replicate] at ht
  have paid : t≤2*k+5 := by omega
  exact ⟨t,paid,Files.space_mono (FileCall.from_clock device port _ _ t ⟨term,home,output⟩) paid⟩

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.DegreeReader

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.DegreeReader.file
