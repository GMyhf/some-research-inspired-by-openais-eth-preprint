import Paper7.QuantumDoubledGeometryFile
import Paper7.NativeDfsUnaryRecordList

/-! The quantities needed by the root caller are also ordinary
outputs. Bind n, G and the free-terminal count from the same real
mask and circuit, for subsequent geometry or local-table requests. -/
noncomputable section
namespace Paper7.QuantumMeasuredParameters
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumEndpointScan QuantumMeasuredSource QuantumMeasuredFlags QuantumMeasuredBare QuantumMeasuredSelections QuantumDoubledNames
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages NativeDfsControl.Files
structure Input where
  n:ℕ
  gs:List (Gate n)
  x:Basis n
  z:Basis n
  J:Finset (Fin n)
def Input.source (i:Input):=bytes i.gs i.x i.z i.J
def Input.u (i:Input):Fin 1→ℕ:=fun _=>i.source.length
def Input.env (i:Input):Fin 4→ℕ:=extend (extend (extend i.u i.n) (stages i.gs)) (opens i.gs i.J)
def Input.mem (i:Input):ℤ→Bool:=rows 0 (memory i.source) (bare.rows i.u)
def limit:Term 1:=(Term.constant 32).times (T.plus (.constant 1))
def three (p:Plan 4):Plan 1:=select_ (QuantumGraphCounters.head_ tot N)
  (select_ (QuantumShiftedTests.lift_ tot.up (QuantumGraphCounters.count_ (len tot N).up index))
    (select_ (selectRank (stop tot N).up.up N.up.up N.up.up index) p))
theorem bound_ (i:Input):i.n≤ i.source.length ∧ stages i.gs≤ i.source.length ∧ opens i.gs i.J≤ i.n:=by
  have size:= (layout i.gs i.x i.z i.J).1
  have g:= (stages_le i.gs).trans (QuantumMatrixPass.bounds i.gs i.x i.z).2
  have f:opens i.gs i.J≤ i.n:=by rw [size_,Fintype.card_coe];exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  change i.source.length=2*i.n+1+_ at size;omega
theorem measured (p:Plan 4) (i:Input):let U:=limit.eval i.u;let C:=kmax.eval i.u
    text_ U i.mem C (three p) i.u=text_ U i.mem C p i.env:=by
  let v:=extend i.u i.n;let g:=stages i.gs;let w:=extend v g;let f:=opens i.gs i.J
  let t:=i.source.length;let L:=(QuantumCircuitFile.write i.gs i.x i.z).length;let B:=(stop tot N).eval v;let C:=kmax.eval i.u;let U:=limit.eval i.u
  have c:Checked i.gs i.J L t B C i.mem:=actual i.gs i.x i.z i.J
  have sz:t=2*i.n+1+L:=(layout i.gs i.x i.z i.J).1
  have l_:(len tot N).eval v=L:=by change t-(2*i.n+1)=L;omega
  have u_:U=32*(t+1):=rfl;obtain ⟨xn,xg,xf⟩:=bound_ i
  change i.n≤t at xn;change g≤t at xg;change f≤ i.n at xf
  have room:t≤C:=c.before.trans ((Nat.le_add_right ..).trans c.budget)
  change text_ U i.mem C (three p) i.u=_
  rw [three,selected_ _ _ _ _ _ i.n _ (by omega) (by intro d _;exact header tot N (extend i.u d) i.mem C c)]
  rw [selected_ _ _ _ _ _ g _ (by omega) (by
    intro j _;let z:=extend v j;have addr:tot.up.eval z+(C-t)=C:=by rw [Term.lifted];change t+(C-t)=C;omega
    rw [←addr,QuantumShiftedTests.interpreted]
    have data_:Ready i.gs ((len tot N).up.eval z) (C-t) (QuantumShiftedTests.memory i.mem (tot.up.eval z)):=by
      rw [Term.lifted,l_,Term.lifted];exact c.graph
    have idx:index.eval z=j:=index_value v j
    simpa only [idx] using QuantumGraphCounters.total (len tot N).up index z _ (C-t) data_)]
  rw [selected_ _ _ _ _ _ f _ (by omega) (by
    intro j _;let z:=extend w j
    have nv:N.up.up.eval z=i.n:=by rw [Term.lifted,Term.lifted];exact index_value i.u i.n
    have seed:Checked i.gs i.J L t ((stop tot N).up.up.eval z) C i.mem:=by rw [Term.lifted,Term.lifted];exact c
    have idx:index.eval z=j:=index_value w j
    simpa only [idx,nv] using rank_ (stop tot N).up.up N.up.up N.up.up index z i.mem C seed nv nv.le)]
  rfl
theorem plan_file (p:Plan 4):Prints Input.source (fun i=>text_ (limit.eval i.u) i.mem (kmax.eval i.u) p i.env):=by
  obtain ⟨D,o,f,A,e,clk,output⟩:=CircuitBlocks.Boundary.Emit.plain_plan bare (three p) limit kmax
  refine ⟨D,o,f,A,e,clk,?_⟩;intro i
  have doc:=output (Fields.word i.source) (show 0<32*(i.source.length+1) by omega)
  simp only [Fields.bits_word] at doc
  exact (Fields.word_bits _).symm.trans (congrArg Fields.word (doc.trans (measured p i)))
theorem number (j:Term 4) (small:∀i:Input,j.eval i.env≤limit.eval i.u):Prints Input.source (fun i=>tally (j.eval i.env)):=by
  apply (plan_file (times j (literal [true]))).congr;intro i
  rw [repeat_ _ _ _ _ _ _ (small i)]
  simp [literal_,←List.map_eq_flatMap,tally]
#print axioms plan_file
end Paper7.QuantumMeasuredParameters
end
