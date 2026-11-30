import Paper7.CircuitLanguageResidueDigits
import Paper7.FinitePrecisionUniversalBits
import Paper7.AlgebraPermissionIndexedFile
import Paper7.NativeBinaryMapDisjoint
import Paper7.NativeBinaryMapTemplate

/-! Write one standard compact-CNF integer field at an arbitrary
public destination. Pascal rows first form its binary digits and an
actual reverse-indexed row sweep writes the source's MSB-first field.
All other bytes of the accumulating query survive below the work area. -/
namespace Paper7.PermissionExposedWriteField
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation NativeBinary CircuitEncoding.Code
def reverseT (w a:Term d):Term (d+1):=a.up.plus ((w.up.minus (.constant 1)).minus (ResidueSlices.index d))
def write (w n dst cap:Term d):Family d:=let a:=ResidueDigits.place w n cap;let source:=reverseT w a
  .seq (ResidueDigits.code w n cap)
    (.branch n (.constant 0) (zeroTemplate w dst) (mapTemplate w source source dst (fun x _=>x)))
theorem address (w a:Term d) (v:Fin d→ℕ) (i:ℕ):
    (reverseT w a).eval (extend v i)=a.eval v+(w.eval v-1-i):=by
  simp only [reverseT,Term.plus,Term.minus,Term.eval,Bin.eval,Term.lifted,ResidueSlices.index,extend,Fin.lastCases_last]

theorem written (w n dst cap:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (room:dst.eval v+w.eval v≤cap.eval v)
    (fits:n.eval v<2^w.eval v):
    let out:=rows 0 m ((write w n dst cap).rows v)
    view out (dst.eval v) (w.eval v)=field (w.eval v) (n.eval v) ∧
      ∀i:ℕ,i ≤ cap.eval v → (i < dst.eval v ∨ dst.eval v+w.eval v ≤ i) → out i=m i:=by
  let a:=ResidueDigits.place w n cap;let old:=rows 0 m ((ResidueDigits.code w n cap).rows v)
  obtain ⟨source,keep⟩:=ResidueDigits.actual w n cap v m
  have above:cap.eval v<a.eval v:=by
    change cap.eval v<(PermissionUniversalPascal.inc cap).eval v+(PermissionUniversalPascal.address w (.constant 1) (ResidueDigits.pred n) (.constant 1)).eval v 
    rw [PermissionUniversalPascal.inc_eval];omega
  by_cases z:n.eval v=0
  · simp only [write,Family.rows,rows_append,Term.eval,if_pos z,zero_template]
    constructor
    · rw [zero_value,low_digits,z,CircuitEncoding.Code.field];apply congrArg List.ofFn;funext i
      rw [UniversalGenerator.digits_bit _ _ (by simpa only [z] using fits)];simp
    · intro i hi area;exact (map_outside _ _ _ _ _ old i area).trans (keep i hi)
  · simp only [write,Family.rows,rows_append,Term.eval,if_neg z,map_template]
    let A:=fun i=>(reverseT w a).eval (extend v i)
    have nonoverlap (i:ℕ) (_:i<w.eval v):A i<dst.eval v ∨ dst.eval v+w.eval v≤A i:=by
      right;change dst.eval v+w.eval v≤(reverseT w a).eval (extend v i)
      rw [address];omega
    constructor
    · rw [map_disjoint _ A A _ _ old nonoverlap nonoverlap]
      apply congrArg List.ofFn;funext i
      change old ((reverseT w a).eval (extend v i.val))=FiniteThreshold.digits (w.eval v) (n.eval v) i
      rw [address,UniversalGenerator.digits_bit _ _ fits]
      exact source ⟨w.eval v-1-i.val,by have:=i.isLt;omega⟩ z
    · intro i hi area;exact (map_outside _ _ _ _ _ old i area).trans (keep i hi)

#print axioms written
end Paper7.PermissionExposedWriteField
