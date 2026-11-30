import Paper7.NativeValueOracleBatch
import Paper7.NativeValueCountAddresses
import Paper7.NativeDfsCreationPrecision

/-! The O1 answer tape is the actual width-w residue, in the original
little-endian basis convention, rather than an unreduced path count. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Relativized ReductionLanguages

theorem observed (O:Input→ℕ) (x:Input) (p w:ℕ) (h:p≤w):
    (queries x p w).map (CountBits.oracle O)=
      NativeBinary.encode w (((O x:FinitePrecision.Word p).val:ℕ):FinitePrecision.Word w):=by
  rw [NativeDfsLeaf.FrozenInput.extension p w h,NativeBinary.encode_cast]
  simp only [queries,List.map_append,List.map_map,List.map_replicate]
  apply congrArg₂ List.append _ rfl
  rw [NativeBinary.low_digits]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [CountBits.answered]

theorem Relative.congr {α:Type u} {A:Files.Word→Bool} {src x y:α→Files.Word}
    (machine:Relative A src x) (same:∀a,x a=y a):Relative A src y:=by
  obtain ⟨q,k,M,o,B,e,correct⟩:=machine
  refine ⟨q,k,M,o,B,e,?_⟩
  intro a
  simpa only [same a] using correct a

theorem coordinate {α:Type} {src:α→Files.Word} {input:α→Input} {p w:α→ℕ}
    {x:(a:α)→FinitePrecision.Word (p a)} (O:Input→ℕ)
    (arg:Prints src (fun a=>Fields.bits (input a))) (low:Prints src (fun a=>tally (p a)))
    (high:Prints src (fun a=>tally (w a))) (pos:∀a,0<p a) (extends_:∀a,p a≤w a)
    (value:∀a,(O (input a):FinitePrecision.Word (p a))=x a):
    Relative (CountBits.oracle O) src (fun a=>NativeBinary.encode (w a) ((x a).val:FinitePrecision.Word (w a))):=by
  apply (batch (menu arg low high pos) (CountBits.oracle O)).congr
  intro a
  rw [observed O _ _ _ (extends_ a),value]

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.coordinate
