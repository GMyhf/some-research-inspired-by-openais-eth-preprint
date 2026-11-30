import Paper7.DNNFOriginalPublicSourceGeometry
import Paper7.DNNFOriginalRawOutput

/-! Every raw machine gate bit belongs to a genuine decomposable and
deterministic DAG accepting exactly the original CNF assignments.
The binding includes the root, so it survives projection and file writing. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitRows BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource OrdinaryFile.Writer

theorem transport_bus {M N w : ℕ} (eq:N=M) {V : Type} [DecidableEq V] (e : V≃Fin m)
    (x : NicePin (addressWidth m) N w→Bool) (y : NicePin (addressWidth m) M w→Bool)
    (same:∀p,x p=y (cast (congrArg (fun j=>NicePin (addressWidth m) j w) eq) p))
    (D : DAG V (M*2^w*5)) (bits:(niceBlock (addressWidth m) M w).run y=dagPins e D)
    (F : (V→Bool)→Prop) (dec:D.Decomp) (det:D.Deterministic) (models:∀z,D.sem z D.root↔F z):
    ∃G : DAG V (N*2^w*5), (niceBlock (addressWidth m) N w).run x=dagPins e G ∧
      G.Decomp ∧ G.Deterministic ∧ ∀z,G.sem z G.root↔F z:=by
  subst M
  exact ⟨D,(funext same) ▸ bits,dec,det,models⟩

theorem represents_cnf (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    let P:=plan s F w
    ∃D : DAG (Fin m) (P.layout.count*2^w*5), (niceBlock (addressWidth m) P.layout.count w).run (pins P)=dagPins (Equiv.refl _) D ∧
      D.Decomp ∧ D.Deterministic ∧ ∀z,D.sem z D.root ↔ Holds F z:=by
  let B:=normalized s F w
  let P:=plan s F w
  obtain ⟨empty,ok,bw,rel⟩:=source_normalized s F w good
  have rep:=source_represents s F w good
  let width:=B.ordered_bounded (Equiv.refl _) w bw
  let D:=((B.orderedRecords (Equiv.refl _)).table width).dag
  obtain ⟨dec,det,truth⟩:=padded_root_spec (Equiv.refl _) B w empty ok bw
  have count:P.layout.count=B.size:=(congrArg Layout.count rep.layout).trans (skeleton_count _)
  exact transport_bus count (Equiv.refl _) (pins P) _ (rep.compile width) D (niceBlock_value (Equiv.refl _) _ width)
    (Holds F) dec det (fun z=>(truth z).trans (rel z))

theorem machine_cnf : ∃C e : ℕ,∀{m : ℕ}(s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),Proper s F w→
    let P:=plan s F w
    let xs:=PrefixFile.envelope s F w
    ∃(t : ℕ)(D : DAG (Fin m) (P.layout.count*2^w*5)), t≤C*(originalSize s F w+2^w+1)^e ∧ rawStopped rawDAG xs t ∧
      (∀q,rawOut rawDAG xs t (originalPos s F w q)=dagPins (Equiv.refl _) D q) ∧
      D.Decomp ∧ D.Deterministic ∧ ∀z,D.sem z D.root↔Holds F z:=by
  obtain ⟨C,e,M⟩:=original_dag
  refine ⟨C,e,?_⟩;intro m s F w good
  obtain ⟨D,eq,dec,det,sem⟩:=represents_cnf s F w good
  obtain ⟨t,clock,halt,cells⟩:=M s F w good
  exact ⟨t,D,clock,halt,fun q=>(cells q).trans (congrFun eq q),dec,det,sem⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.machine_cnf
