import Paper7.NativeValuePacketMatrix
import Paper7.NativeValueOraclePrepare

/-! Every coordinate of the actual integral creation representative,
at the creation width or any later width, on the same single O1
machine and in one jet-major output file. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages

def Request.value (a:Request):Files.Word:=
  PermissionCoordinateInput.xBlock a.w a.b.ell (a.b.n+1) (a.b.array a.w)

theorem packet (O:Input→ℕ) (standard:CountCompiler.IsCount O):
    Relative (CountBits.oracle O) Request.file Request.value:=by
  obtain ⟨C,e,correct⟩:=correct_query O standard
  apply (batch (matrix_questions C e) (CountBits.oracle O)).congr
  intro a
  simp only [Request.questions,List.map_flatMap,Request.value,PermissionCoordinateInput.xBlock,
    PermissionCoordinateInput.words]
  apply List.flatMap_congr
  intro j hj
  have hit:j<a.b.ell*(a.b.n+1):=List.mem_range.mp hj
  let u:Fin a.b.ell:=⟨a.row j,(Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).2 hit⟩
  let v:Fin (a.b.n+1):=⟨a.col j,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  change (queries (a.b.query C e u.val v.val) a.b.p a.w).map (CountBits.oracle O)=
    NativeBinary.encode a.w (a.b.array a.w u.val v.val)
  rw [observed O _ _ _ a.le_,correct a.b u v,a.b.later_coord a.w u v]

theorem ordinary_O1:
    ∃O:Input→ℕ,SharpP O ∧ CountCompiler.IsCount O ∧
      Relative (CountBits.oracle O) Request.file Request.value ∧ Relative (CountBits.oracle O) Cell.file Cell.value:=by
  obtain ⟨O,sharp,standard,_⟩:=CountCompiler.complete
  exact ⟨O,sharp,standard,packet O standard,requested O standard⟩

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.ordinary_O1
