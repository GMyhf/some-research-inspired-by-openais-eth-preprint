import Paper7.DNNFOriginalPublicMarkTable

/-! A raw-file machine retains all gate fields and computes every
original context mark on the same finite run. The marks are tied to
this particular decomposable DAG and its original CNF. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer OrdinaryScan

def rawMarked : Family 5:=.seq rawDAG (fillMark (ports originalGeometry))
def flagPos (q : Ports ℕ) (g i : ℕ):=markAddr (q.end_+g*(6*q.bound)) g (rootNumber q.n q.r) (i+1)

structure Marked (q : Ports ℕ) (e : V≃Fin m) (D : DAG V g) (mem : ℤ→Bool):Prop extends GateMemory q e D mem where
  flags : ∀i:Fin g,mem (flagPos q g i.val)=(mark D).flags[i.val]

theorem marked_bank {V W : Type} [DecidableEq V] [DecidableEq W] (e : V≃Fin m) (f : W≃Fin n) (s : Shape (Fin (m+n)))
    (F : CNF (Fin (m+n))) (w : ℕ) (good:Proper s F w):
    let P:=plan s F w
    let v:=extracted s F w
    let mem:=rows 0 (SourceTape.input (bitsOf s F)) (rawMarked.rows v)
    ∃D : DAG (V⊕W) (P.layout.count*2^w*5),Marked ((ports originalGeometry).values v) (joined e f) D mem ∧
      D.Decomp ∧ D.Deterministic ∧ ∀z,D.sem z D.root↔Holds F (z ∘ (joined e f).symm):=by
  let v:=extracted s F w
  let p:=ports originalGeometry
  let old:=rows 0 (SourceTape.input (bitsOf s F)) (rawDAG.rows v)
  obtain ⟨D,B,_,dec,det,truth⟩:=original_bank e f s F w good
  have inv:=inventory originalGeometry v (original_geometry s F w) good _ (all_numerals s F w good)
  have aw:addressWidth (m+n)<p.bound.eval v:=(size_bounds inv).2.2.2.1
  obtain ⟨kept,table⟩:=mark_table B aw
  refine ⟨D,?_,dec,det,truth⟩
  simp only [rawMarked,Family.rows,Flat.rows_append]
  refine ⟨B.transfer aw (fun j hj=>(kept j hj).symm),?_⟩
  intro i
  have marked:=(table D.root (i.val+1) (by omega)).trans (marked_root D i)
  rw [upper_eq B,B.root] at marked
  exact marked

theorem original_marks {V W : Type} [DecidableEq V] [DecidableEq W] (e : V≃Fin m) (f : W≃Fin n):
    ∃C power : ℕ,∀(s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (w : ℕ),Proper s F w→
      let P:=plan s F w
      let xs:=PrefixFile.envelope s F w
      ∃(t : ℕ)(D : DAG (V⊕W) (P.layout.count*2^w*5)),
        t≤C*(originalSize s F w+2^w+1)^power ∧ rawStopped rawMarked xs t ∧
        Marked ((ports originalGeometry).values (extracted s F w)) (joined e f) D (rawOut rawMarked xs t) ∧
        D.Decomp ∧ D.Deterministic ∧ ∀z,D.sem z D.root↔Holds F (z ∘ (joined e f).symm):=by
  obtain ⟨C,p,M⟩:=raw_execute rawMarked
  refine ⟨C,p,?_⟩;intro s F w good
  obtain ⟨t,clock,halt,tape⟩:=M s F w
  obtain ⟨D,B,dec,det,model⟩:=marked_bank e f s F w good
  exact ⟨t,D,clock,halt,tape ▸ B,dec,det,model⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.original_marks
