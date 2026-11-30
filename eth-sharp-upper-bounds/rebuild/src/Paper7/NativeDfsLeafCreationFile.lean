import Paper7.NativeDfsLeafCreationRequest

/-! Physical lookup of a vertex's creation record and physical
selection of its ordered incident port bits on the same file. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.CreationRequest
open NativeDfsNetwork.Directory.Creation NativePhysicalSlots.Stream PermissionExposedPublicPowers
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ordinary (side:Bool):
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,PrintsWithin D o f (fun n=>A*(n+1)^e) ∧
    ∀(E V H q RV RE:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin H) (Y X σ:Fin E→Bool) (p:ℕ→Origin),
    q<(if side then H else V)→
    let B:=originWidth RV RE;let i:=if side then V+q else q
    Fields.bits (f (RawFamily.binarySource (by decide:6≤252) (env E V H q RV RE) (file x y Y X σ B p)))=
      pair B (p i).1 (p i).2++selected side x y q σ:=by
  obtain ⟨D,o,f,A,e,clk,printed⟩:=physical (by decide:6≤252) (family reserved radix) (query side) radix (top reserved radix)
  refine ⟨D,o,f,A,e,clk,?_⟩;intro E V H q RV RE x y Y X σ p own
  exact (printed _ _ (Nat.zero_lt_succ _)).trans (output side x y Y X σ q RV RE p own)

end Paper7.NativeDfsLeaf.CreationRequest
#print axioms Paper7.NativeDfsLeaf.CreationRequest.ordinary
