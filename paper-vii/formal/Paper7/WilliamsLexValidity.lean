import Paper7.WilliamsLexEvidence

noncomputable section
namespace Paper7.WilliamsLex.Evidence
open WilliamsHierarchy WilliamsTableau NativeDfsControl NativeDfsControl.Files
open MainUniform MainUniform.Numbers MainUniform.SumDispatch MainUniform.SparseLogic
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages CircuitEncoding
variable {p:WilliamsHierarchy.Program}
theorem all_points (V:ReductionLanguages.Verifier):
    Test (file (p:=p)) (fun q=>Valid (CircuitLanguages.Fields.word q.I.x) ((q.instance_ V).history p)):=by
  let n:=fun q:Evidence p=>2^(q.I.h+q.I.d)
  let src:=key (file (p:=p)) (n:=n)
  let I:=fun j:Item n=>j.1.instance_ V
  let y:=fun j:Item n=>FiniteThreshold.digits ((I j).h+(I j).d) j.2.val
  let row:=fun j:Item n=>(I j).atAddress (y j)
  have old:Computes src (file∘Sigma.fst):=(copy src).computes.first
  have orig:Computes src (Instance.source∘I):=old.then_ ((compiled_file V).reindex Sigma.fst)
  have field_:Computes src (fun j=>List.ofFn (y j)):=WilliamsTableau.Fields.unary (fun j:Item n=>j.2.isLt)
    (plus (Access.hSize orig) (Access.dSize orig)) (copy src).computes.second
  have request:Computes src (Location.file∘row):=by
    apply (orig.both field_).congr;intro j;change Files.pair _ _=Files.pair _ _
    rw [(I j).address_bits];rfl
  have test:Test src (fun j=>Location.good p (row j)):=request.then_ ((Location.goodFile p).reindex row)
  apply replace (everyRow region_count test)
  intro q;apply Iff.trans _ ((q.instance_ V).all_addresses p)
  constructor
  · intro all_ z;let i:Fin (n q):=⟨FiniteThreshold.number z,FiniteThreshold.number_lt z⟩
    have v:y ⟨q,i⟩=z:=FiniteThreshold.number_injective _ (FiniteThreshold.number_digits _ _ (FiniteThreshold.number_lt z))
    have row_:row ⟨q,i⟩=(q.instance_ V).atAddress z:=congrArg (q.instance_ V).atAddress v
    exact row_ ▸ all_ i
  · exact fun h i=>h (y ⟨q,i⟩)
theorem validity_file (p:WilliamsHierarchy.Program):Test (file (p:=p)) valid:=by
  obtain ⟨V,law⟩:=lookup_verifier
  apply replace (all_points V)
  intro q
  have eq_:(q.compiled V).eval=q.wire:=by
    funext y
    apply Bool.eq_iff_iff.mpr
    exact (ExactWidth.truth V (CircuitLanguages.Fields.word q.raw) (span p q.I) y).trans (law _ q.table y)
  have f:(q.instance_ V).witness p=q.wire:=by
    change Evaluator.tape (ExplicitFile.word (q.compiled V)) p q.I.h q.I.d=_
    rw [Evaluator.listed,eq_]
  change Valid _ (decodeTable _ ((q.instance_ V).witness p)) ↔ Valid _ (decodeTable _ q.wire)
  rw [f]
theorem verifier (p:WilliamsHierarchy.Program):∃V:ReductionLanguages.Verifier,∀q:Evidence p,
    Accepts V.decider (CircuitLanguages.Fields.word q.file)↔q.raw.take q.pre.length=q.pre ∧ q.valid:=by
  obtain ⟨V,h⟩:=WilliamsTableau.verifier_of_file (NativeValueOracle.Capped.totalize (and_ prefix_file (validity_file p)))
  exact ⟨V,fun q=>(h q).trans yes⟩
end Paper7.WilliamsLex.Evidence
#print axioms Paper7.WilliamsLex.Evidence.verifier
