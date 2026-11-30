import Paper7.PermissionFixedFullRecord
import Paper7.PermissionFixedBareChunks

/-! The bare original named circuit followed by real public-data bits is
converted into one canonical single-namespace signed occurrence file. -/
namespace Paper7.PermissionFixedIndexedPrinter
open PermissionFixedFullRecord PermissionFixedHeaderReader PermissionFixedBareChunks
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open CircuitEncoding NativeBinary
def layout:Layout 4:=⟨.var 0,.var 1,.var 2,.var 3⟩
def up (T:Layout d):Layout (d+1):=⟨T.sourceWidth.up,T.gates.up,T.length.up,T.inputs.up⟩
def width5:Term 5:=.var 4
def block:PermissionRecordChunks.Chunk 5:=(up layout).code width5
theorem rounding (T:Layout d) (v:Fin d→ℕ) (j:ℕ):((up T).rounded).eval (extend v j)=T.rounded.eval v:=by
  simp only [Layout.rounded,Layout.clauses,Layout.varCount,Layout.names,Layout.mass,Layout.firstPin,Layout.lastGate,
    Layout.pins,Layout.fileBytes,up,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,Term.lifted]
theorem original:∃M:Decider,∃o:Fin M.k,∃f:Input→Input,∃C e:ℕ,
    PrintsWithin M o f (fun l=>C*(l+1)^e) ∧ ∀(w:ℕ) (c:Circuit (Fin w)) (positive:0<w) (bs:List Bool) (small:bs.length≤w),
      let xs:=PermissionFixedRecordBytes.input c bs
      w≤xs.length → f (Fields.word xs)=Fields.word (PermissionIndexedFile.write (encoded c positive bs small)):=by
  obtain ⟨M,o,f,C,e,run_,output_⟩:=printed block layout.rounded
  refine ⟨M,o,f,C,e,run_,?_⟩
  intro w c positive bs small xs budget
  let v:=dims c bs;let k:=Nat.clog 2 (layout.rounded.eval v);let z:=extend v k
  have up_ (t:Term 4):t.up.eval z=t.eval v:=Term.lifted ..
  have dims_:Matches (up layout) z c bs:=⟨up_ _,up_ _,up_ _,up_ _⟩
  have width:width5.eval z=Nat.clog 2 ((up layout).rounded.eval z):=by rw [show width5.eval z=k from rfl,rounding]
  have bytes:=collected (up layout) width5 z c positive bs small dims_ width
  have actual:=output_ w c bs _ budget (by change 0<_+1;omega) bytes
  rw [←Fields.word_bits (f (Fields.word xs)),actual]
#print axioms original
end Paper7.PermissionFixedIndexedPrinter

