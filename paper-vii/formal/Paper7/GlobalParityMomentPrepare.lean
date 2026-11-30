import Paper7.GlobalParityMomentFrame
import Paper7.GlobalParityMomentPublicWords
import Paper7.GlobalParityMomentRequest
import Paper7.NativeDfsPolynomialFiles

/-! The original public word, witness width, moment index, and coordinate
alone generate the entire seven-track query input. The extension width,
coordinate mask and binary exponent are ordinary printed files. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open NativeDfsControl NativeDfsControl.Files GlobalParityBinaryTower GlobalParityFieldArithmetic
open PermissionFixedPhysicalMap CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
theorem op2 {α:Type} (src:α→Word) (a b:α→ℕ) (x:Prints src (fun z=>tally (a z))) (y:Prints src (fun z=>tally (b z)))
    (f:Term 2):Prints src (fun z=>tally (f.eval (![a z,b z]))):=by
  apply Files.term src (by decide:2≤252) (fun z=>![a z,b z]) _ f
  intro k;fin_cases k;exact x;exact y
theorem blanks {α:Type} (src:α→Word) (a:α→ℕ) (x:Prints src (fun z=>tally (a z))):
    Prints src (fun z=>List.replicate (a z) false):=by
  exact (x.then_ (substitute _ (fun _=>[false]))).congr (fun z=>by rw [←List.map_eq_flatMap,List.map_const'];simp [tally])
theorem mask_built {α:Type} (src:α→Word) (r:α→Probe) (wide:Prints src (fun z=>tally (width (level (r z).n))))
    (col:Prints src (fun z=>tally (r z).a.val)):Prints src (fun z=>dualBits (mask _ (r z).a)):=by
  let m:=fun z=>width (level (r z).n);let a:=fun z=>(r z).a.val
  have rest:Prints src (fun z=>tally (m z-(a z+1))):=op2 src m a wide col ((Term.var 0).minus ((Term.var 1).plus (.constant 1)))
  have mask_:Prints src (fun z=>List.replicate (a z) false++(true::List.replicate (m z-(a z+1)) false)):=
    (blanks src a col).append ((constant src [true]).append (blanks src _ rest))
  exact mask_.congr (fun z=>(mask_layout (r z).a).symm.trans (mask_word _ _).symm)

theorem prepared {α:Type} (src:α→Word) (r:α→Probe)
    (orig:Prints src (fun z=>Fields.bits (r z).x)) (num:Prints src (fun z=>tally (r z).n))
    (power:Prints src (fun z=>tally (r z).j)) (col:Prints src (fun z=>tally (r z).a.val)):
    Prints src (fun z=>Fields.bits (requestInput (r z))):=by
  have wide:=dyadic_from src (fun z=>(r z).n) (fun z=>(r z).pos) num
  have exponent:=binary_from src (fun z=>(r z).j) power
  have mask_:=mask_built src r wide col
  have pay:Prints src (fun z=>pub (r z)):=(mask_.append exponent).append orig
  apply query_frame src (by decide:4≤123) (fun z=>v (r z)) (fun z=>pub (r z)) _ pay
  intro j;fin_cases j
  · exact wide
  · exact exponent.length_.congr (fun z=>by rw [NativeJetBinaryPower.binary_length];rfl)
  · exact orig.length_.congr (fun z=>congrArg tally List.length_ofFn)
  · exact num
theorem costed {α:Type u} (x y:α→Input) (h:Computed x y):Computes (fun a=>Fields.bits (x a)) (fun a=>Fields.bits (y a)):=by
  obtain ⟨D,o,A,e,actual⟩:=h
  refine ⟨D,o,A,e,?_⟩;intro a
  obtain ⟨t,ht,at_⟩:=actual a
  have len:(Fields.bits (x a)).length=(x a).1:=List.length_ofFn
  change ∃t≤A*((Fields.bits (x a)).length+1)^e, FileCall.Returns D o (Fields.word (Fields.bits (x a))) (Fields.word (Fields.bits (y a))) t (A*((Fields.bits (x a)).length+1)^e)
  rw [Fields.word_bits,Fields.word_bits,len]
  exact ⟨t,ht,space_mono (FileCall.from_clock D o _ _ t at_) ht⟩
#print axioms prepared
end Paper7.GlobalParityMoment
end
