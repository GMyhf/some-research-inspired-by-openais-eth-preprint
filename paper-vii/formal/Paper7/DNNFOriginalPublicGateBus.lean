import Paper7.DNNFOriginalPublicGateGrid

/-! The output positions give every pin of the normalized gate bus,
including the binary number of the root. No decomposition record, gate
index or root word appears in the input configuration. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter
open SourceTape SourceTape.BagSource LocalScanner ClauseScan OrdinaryFile.Writer

def rootNumber (n r : ℕ):=4+5*(r*(n-1))
def topNode (P : RecordPlan Bool a w):Fin P.layout.count:=⟨P.layout.count-1,by have h:=Absolute.count_positive P.layout;omega⟩
theorem root_number (P : RecordPlan Bool a w):
    ((addrCode P.layout.count w) (entry (topNode P) (zeroRow w) .result)).val=rootNumber P.layout.count (2^w):=by
  rw [gate_address];simp [rootNumber,topNode,zeroRow,Part.number]
theorem root_read (P : RecordPlan Bool a w) (j : ℕ):
    (OrdinaryFile.Writer.rootBit j).run (pins P) ()=(rootNumber P.layout.count (2^w)).testBit j:=by
  have rootword:(pins P) ∘ NicePin.root=addressBits (topNode P):=by
    funext b;exact compiled_pin P (.root b)
  rw [OrdinaryFile.Writer.rootBit,selectNode_value _ _ _ _ (topNode P) rootword]
  exact congrArg (fun n : ℕ=>n.testBit j) (root_number P)

def busPos (p : Ports ℕ) (P : RecordPlan Bool a w):Bus a (P.layout.count*2^w*5)→ℕ
  | .inr j => MaskTable.address p.digits p.bound j.val (rootNumber p.n p.r)
  | .inl ⟨x,q⟩=>
    let z:=(addrCode P.layout.count w).symm x
    gatePos p z.1.1.val z.1.2.val z.2 (Column.ofPin q) (digit q)

theorem bus_field {p : Ports (Term d)} {v : Fin d→ℕ} {P : RecordPlan Bool a w} (D:Data (p.values v) P old) (q : Bus a (P.layout.count*2^w*5)):
    let out:=rows 0 old ((gateGrid p).rows v)
    out (busPos (p.values v) P q)=(niceBlock a P.layout.count w).run (pins P) q:=by
  cases q with
  | inr j=>
    have pos:rootNumber P.layout.count (2^w)<P.layout.count*2^w*5:=by rw [←root_number];exact Fin.is_lt _
    have bounds:=size_bounds D
    have hnum:rootNumber (p.values v).n (p.values v).r=rootNumber P.layout.count (2^w):=by rw [D.nodes,D.masks]
    have jsmall:j.val<(p.values v).bound:=j.isLt.trans_le ((addr_linear _).trans bounds.2.2.2.2.le)
    have num:=D.binary j.val jsmall (rootNumber (p.values v).n (p.values v).r) (by rw [hnum];have :=pos.trans bounds.2.2.2.2;omega)
    change (rows _ _ _) _=(Block.vector _ _).run (pins P) j
    rw [Block.run_vector,root_read]
    exact ((gate_grid D).2 _ num.1).trans (num.2.trans (congrArg (fun n:ℕ=>n.testBit j.val) hnum))
  | inl g=>
    obtain ⟨x,q⟩:=g
    let z:=(addrCode P.layout.count w).symm x
    change (rows _ _ _) _=(dependentBank _ (fun u=>GatePin a u.val) _).run _ ⟨x,q⟩
    rw [dependentBank_run,normalizeGate,gateBank_run]
    exact typed_cell D z.1.1 z.1.2 z.2 q x.isLt.le

def rawDAG : Family 5:=.seq rawNumerals (gateGrid (ports originalGeometry))
def originalPos (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):=
  busPos ((ports originalGeometry).values (extracted s F w)) (plan s F w)

theorem all_gates (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ) (good:Proper s F w):
    let P:=plan s F w
    let out:=rows 0 (SourceTape.input (bitsOf s F)) (rawDAG.rows (extracted s F w))
    ∀q : Bus (addressWidth m) (P.layout.count*2^w*5),
      out (originalPos s F w q)=(niceBlock (addressWidth m) P.layout.count w).run (pins P) q:=by
  have D:=inventory originalGeometry (extracted s F w) (original_geometry s F w) good _ (all_numerals s F w good)
  dsimp only;intro q
  simp only [rawDAG,Family.rows,Flat.rows_append]
  exact bus_field D q

theorem original_dag : ∃C e : ℕ,∀{m : ℕ}(s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ),Proper s F w→
    let P:=plan s F w
    let xs:=PrefixFile.envelope s F w
    ∃t,t≤C*(originalSize s F w+2^w+1)^e ∧ rawStopped rawDAG xs t ∧
      ∀q : Bus (addressWidth m) (P.layout.count*2^w*5),
        rawOut rawDAG xs t (originalPos s F w q)=(niceBlock (addressWidth m) P.layout.count w).run (pins P) q:=by
  obtain ⟨C,e,all_⟩:=raw_execute rawDAG
  refine ⟨C,e,?_⟩;intro m s F w good
  obtain ⟨t,time,stop,_data⟩:=all_ s F w
  exact ⟨t,time,stop,_data ▸ all_gates s F w good⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.original_dag
