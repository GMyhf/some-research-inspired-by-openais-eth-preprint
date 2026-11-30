import Paper7.DNNFOriginalPublicGateLinear

/-! Both choices of projection refer to the same original CNF and the
same physical gate bank. Live pruning requires uniqueness of the
declared hidden witnesses for determinism. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer OrdinaryScan

theorem original_bank {V W : Type} [DecidableEq V] [DecidableEq W] (e : V≃Fin m) (f : W≃Fin n) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n)))
    (w : ℕ) (good:Proper s F w):
    let P:=plan s F w
    let v:=extracted s F w
    let mem:=rows 0 (SourceTape.input (bitsOf s F)) (rawDAG.rows v)
    ∃D : DAG (V⊕W) (P.layout.count*2^w*5),GateMemory ((ports originalGeometry).values v) (joined e f) D mem ∧
      (∀q,mem (originalPos s F w q)=dagPins (joined e f) D q) ∧
      D.Decomp ∧ D.Deterministic ∧ ∀z,D.sem z D.root↔Holds F (z ∘ (joined e f).symm):=by
  let E:=joined e f
  let v:=extracted s F w
  let p:=ports originalGeometry
  let P:=plan s F w
  have info:=inventory originalGeometry v (original_geometry s F w) good _ (all_numerals s F w good)
  obtain ⟨G,B,dec,det,truth⟩:=represents_cnf s F w good
  let D:=renameDAG E.symm G
  have fields:(niceBlock _ P.layout.count w).run (pins P)=dagPins E D:=B.trans (variable_pins E G).symm
  have base:=gate_memory info E D fields (root_eq info G B)
  refine ⟨D,?_,fun q=>(all_gates s F w good q).trans (congrFun fields q),variable_decomp E.symm G dec,variable_det E.symm G det,?_⟩
  · simp only [rawDAG,Family.rows,Flat.rows_append];exact base
  · intro z;exact (variable_sem E.symm G z G.root).trans (truth _)

theorem selected_model {V W : Type} [DecidableEq V] [DecidableEq W] (e : V≃Fin m) (f : W≃Fin n)
    (D : DAG (V⊕W) g) (F : CNF (Fin (m+n))) (prune : Bool)
    (dec:D.Decomp) (det:D.Deterministic) (truth:∀z,D.sem z D.root↔Holds F (z ∘ (joined e f).symm))
    (unique:prune=true→∀(x : V→Bool)(y z : W→Bool),Holds F (Sum.elim x y ∘ (joined e f).symm)→
      Holds F (Sum.elim x z ∘ (joined e f).symm)→y=z):
    let G:=OrdinaryFile.Writer.selected prune D
    G.Decomp ∧ (prune=true→G.Deterministic) ∧ ∀x,G.sem x G.root ↔ ∃y:W→Bool,Holds F (Sum.elim x y ∘ (joined e f).symm):=by
  cases prune with
  | false=>exact ⟨D.project_decomp dec,by simp,fun x=>(D.project_sem dec _ x).trans (exists_congr fun y=>truth (Sum.elim x y))⟩
  | true=>
    have u:UniqueWitness D:=fun x y z hy hz=>unique rfl x y z ((truth _).mp hy) ((truth _).mp hz)
    obtain ⟨d,t,sem⟩:=projected_correct D dec det u
    exact ⟨d,fun _=>t,fun x=>(sem x).trans (exists_congr fun y=>truth (Sum.elim x y))⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.original_bank
