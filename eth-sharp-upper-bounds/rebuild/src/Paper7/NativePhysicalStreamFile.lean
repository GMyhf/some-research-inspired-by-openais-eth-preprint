import Paper7.NativePhysicalStreamPaint

/-! A single ordinary machine executes every bounded public loop,
writes its full guarded data stream, and exports exactly its active
bits as a standard binary file, with its head returned to the origin. -/
namespace Paper7.NativePhysicalSlots.Stream
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Flat Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem physical (hk:k≤252) (pre:Family k) (P:Plan k) (U dst:Term k):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun z=>C*(z+1)^e) ∧
    ∀(v:Fin k→ℕ) (xs:List Bool),0<U.eval v→Fields.bits (f (RawFamily.binarySource hk v xs))=
      text_ (U.eval v) (rows 0 (memory xs) (pre.rows v)) (dst.eval v) P v:=by
  obtain ⟨D,o,f,C,e,run_,contents⟩:=PermissionExposedPairFilter.selected_file (.seq pre (writer P U dst)) hk dst (width U P)
  refine ⟨D,o,f,C,e,run_,?_⟩;intro v xs hp
  let m:=rows 0 (memory xs) (pre.rows v);let ps:=pairs P (U.eval v) m (dst.eval v) v
  have size:ps.length=(width U P).eval v:=by simp only [ps,pairs,List.length_map,List.length_range,width_]
  have record:=written P U dst v m hp
  have bytes:=contents v xs ps size (by simpa only [Family.rows,rows_append] using record)
  exact bytes.trans (chosen P (U.eval v) m (dst.eval v) v hp)

end Paper7.NativePhysicalSlots.Stream
#print axioms Paper7.NativePhysicalSlots.Stream.physical
