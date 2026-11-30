import Paper7.DNNFOriginalPublicByteSource
import Paper7.DNNFOriginalPublicRawExecutor
import Paper7.DNNFOriginalPublicNormalizedFiles

/-! Starting at zero heads with precisely the original three-tag file
and empty work tapes, one fixed ordinary machine writes every typed
record pin of the original normalized plan. All six earlier measurements
come from that same grammar scan, including the number of mask rows. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer
set_option maxRecDepth 8192

def fileSize : Term 5:=((Term.var 1).plus (.var 2)).plus (.var 0)
def originalGeometry : Geometry 5:=⟨fileSize,(Term.constant 8).times fileSize,.var 1,.var 2,.var 4,
  (((Term.constant 2).times (.var 3)).minus (.constant 1)),.var 3⟩
def unpacked : Family 5:=Packed.repack (.var 0) (.var 1) (.var 2)
def rawRecords : Family 5:=.seq unpacked originalGeometry.records

theorem original_geometry (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):
    Exact originalGeometry (extracted s F w) s F w:=by
  refine ⟨?_,?_,rfl,rfl,rfl,?_,rfl⟩
  · change addressWidth m+w+inputLength s F=originalSize s F w
    rw [size_eq];omega
  · change 8*fileSize.eval _≤((Term.constant 8).times fileSize).eval _
    rw [Term.times_value];exact le_rfl
  · simp only [originalGeometry,Term.minus,Term.eval,Bin.eval,Term.times_value]
    change 2*(paths s).length-1=(postorder s).length
    have counts:=tree_counts s;omega

theorem input_extracted (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):
    let v:=extracted s F w
    agree (8*originalGeometry.size.eval v) (rows 0 (SourceTape.input (bitsOf s F)) (unpacked.rows v))
      (NativeBinary.memory (bytes (PrefixFile.envelope s F w))):=by
  let v:=extracted s F w
  have h:=Packed.actual_prefix (Term.var (0:Fin 5)) (.var 1) (.var 2) v (bitsOf s F) rfl
  dsimp only at h
  rw [Packed.length_file] at h
  exact h

theorem raw_record_fields (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    let v:=extracted s F w
    let bank:=rows 0 (SourceTape.input (bitsOf s F)) (rawRecords.rows v)
    ∀i<(plan s F w).layout.count,∀p : RecordPin (addressWidth m) w,
      bank (recordAddress originalGeometry v w (addressWidth m) i p)=((plan s F w).atIndex i).run id p:=by
  let v:=extracted s F w
  let mid:=rows 0 (SourceTape.input (bitsOf s F)) (unpacked.rows v)
  have geo:=original_geometry s F w
  have output:=all_planes originalGeometry v w geo good mid (input_extracted s F w)
  dsimp only
  intro i hi p
  have meaning:=source_row s F w i good hi
  rw [show rawRecords.rows (extracted s F w)=unpacked.rows v++originalGeometry.records.rows v from rfl,Flat.rows_append]
  exact (pin_data originalGeometry geo _ output i meaning.1 p).trans (congrFun meaning.2 p)

theorem original_records : ∃C e : ℕ,∀{m : ℕ}(s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),Proper s F w→
    let xs:=PrefixFile.envelope s F w
    let v:=extracted s F w
    ∃t,t≤C*(originalSize s F w+2^w+1)^e ∧ rawStopped rawRecords xs t ∧
      ∀i<(plan s F w).layout.count,∀p : RecordPin (addressWidth m) w,
        rawOut rawRecords xs t (recordAddress originalGeometry v w (addressWidth m) i p)=((plan s F w).atIndex i).run id p:=by
  obtain ⟨C,e,all_⟩:=raw_execute rawRecords
  refine ⟨C,e,?_⟩;intro m s F w good
  obtain ⟨t,cost,stop,mem⟩:=all_ s F w
  exact ⟨t,cost,stop,fun i hi p=>congrFun mem _ |>.trans (raw_record_fields s F w good i hi p)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.original_records
