import Paper7.DNNFOriginalPublicEdgeSweep
import Paper7.DNNFOriginalPublicJointExecution

/-! One fixed device materializes every original and normalized
coordinate candidate and every local clause value on its data tape.
The dimensions are the finite measurements of the original file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource DefinitionalCNF BitStream WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter Interpreter
open SourceTape SourceTape.BagSource SourceTape.BagSource.ClauseScan SourceTape.BagScan Origins

set_option maxRecDepth 8192

theorem original_to_base (g : Geometry d) (v : Fin d→ℕ) : g.start.eval v≤g.output.eval v:=
  ((structureReader.advances g.start (widthCost g.size) v).trans (localReader.advances (middle g.size g.start) (localCost g.size g.masks) v)).trans (g.origin_before v)

theorem keep_complete {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w)
    (src old mem : ℤ→Bool) (h : Complete g v s F w src old) (same : agree (g.output.eval v) mem old) : Complete g v s F w src mem:=by
  constructor
  · intro i hi;exact (same i (hi.trans_le (original_to_base g v))).trans (h.preserved i hi)
  · intro z hz
    have below:g.localAt.eval v+z<g.pre.eval v:=localReader.contained (middle g.size g.start) (localCost g.size g.masks) v LocalScanner.memoryTape 0 z hz
    exact (same _ (below.trans_le (g.origin_before v))).trans (h.localCell z hz)
  · intro i hi p hp j hj
    exact (same _ (g.desc_room geo i p j hi hp hj)).trans (h.descriptor i hi p hp j hj)

theorem keep_routed {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (geo : Exact g v s F w)
    (old mem : ℤ→Bool) (h : RoutedAt g v s w old) (same : agree (g.afterBanks.eval v) mem old) : RoutedAt g v s w mem:=by
  intro i hi
  obtain ⟨lo,hi_⟩:=h i hi
  have step:g.parents.eval v≤g.afterBanks.eval v:=Nat.le_add_right ..
  exact ⟨StableFilter.transfer _ old mem _ _ _ ((bank_end g geo g.output i hi).trans step) (fun k hk=>(same k hk).symm) lo,
    StableFilter.transfer _ old mem _ _ _ (bank_end g geo g.parents i hi) (fun k hk=>(same k hk).symm) hi_⟩

structure Banks (g : Geometry d) (v : Fin d→ℕ) (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (src mem : ℤ→Bool) : Prop where
  original : Complete g v s F w src mem
  coordinates : RoutedAt g v s w mem
  stages : AllStages g v s w mem

theorem all_banks {s : Shape (Fin m)} {F : CNF (Fin m)} (g : Geometry d) (v : Fin d→ℕ) (w : ℕ)
    (geo : Exact g v s F w) (good : Proper s F w) (old : ℤ→Bool)
    (raw : agree (8*g.size.eval v) old (NativeBinary.memory (bytes (PrefixFile.envelope s F w)))) :
    Banks g v s F w old (rows 0 old (g.nameProgram.rows v)):=by
  let entry:=rows 0 old (g.program.rows v)
  let routed_:=rows 0 entry (g.routeBanks.rows v)
  have original:=joint g v s F w geo old raw
  have values:=(routed g geo good original).2
  have report:=complete_stages g v w geo good old raw
  exact ⟨keep_complete g geo old entry _ original report.1,keep_routed g geo routed_ _ values report.2.1,report.2.2⟩

theorem physical_banks : ∃C e : ℕ,∀{m : ℕ}(s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),Proper s F w→
    let v:=measures s F w
    let src:=NativeBinary.memory (bytes (PrefixFile.envelope s F w))
    let A:=fixedGeometry.nameProgram
    ∃t,t≤C*(originalSize s F w+2^w+1)^e ∧ Banks fixedGeometry v s F w src (outputTape A v src t) ∧ stopped A v src t:=by
  obtain ⟨C,e,hardware⟩:=execute fixedGeometry.nameProgram
  refine ⟨C,e,?_⟩
  intro m s F w good
  let src:=NativeBinary.memory (bytes (PrefixFile.envelope s F w))
  obtain ⟨t,ht,data,halt⟩:=hardware (measures s F w) _ (measures_bound s F w) src
  refine ⟨t,ht,?_,halt⟩
  rw [data]
  exact all_banks fixedGeometry _ w (exact_source s F w) good src (fun _ _=>rfl)

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.physical_banks
