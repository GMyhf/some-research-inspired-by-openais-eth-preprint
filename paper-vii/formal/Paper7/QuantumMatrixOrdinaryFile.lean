import Paper7.QuantumMatrixSource
import Paper7.QuantumDoubledHeight

/-! The ordinary transducer's returned bits contain all original
wire matrices at all source dates. The true integer coordinates fit
strictly inside the signed range, including long H/CH chronologies. -/
set_option maxRecDepth 32768
namespace Paper7.QuantumMatrixPass
open QuantumCircuit QuantumFrontier QuantumNetwork QuantumCircuitFile QuantumCyclotomic QuantumPolynomial QuantumMatrixBlocks
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem cell_file (m:ℤ→Bool) (N:ℕ):agree N (memory (NativeFamilyWindowFile.cells m N)) m:=by
  intro j hj
  rw [NativeUnaryHeader.at_nat];simp [NativeFamilyWindowFile.cells,List.getElem?_range hj]
theorem span_ (gs:List (Gate n)) (x z:Basis n) (p:Fin gs.length) (u:Fin n):
    let size:=(write gs x z).length
    result size p.val u.val+16*width size≤(limit L).eval (fun _:Fin 1=>size):=by
  let size:=(write gs x z).length;obtain ⟨ns,bs⟩:=bounds gs x z
  have out:(limit L).eval (fun _:Fin 1=>size)=base size (size+1) 0:=by simp only [limit,baseT,Term.plus,Term.times_value,Term.eval,Bin.eval,W];rfl
  change result size p.val u.val+16*width size≤(limit L).eval (fun _:Fin 1=>size)
  rw [out];exact room (after _ _ _ _ _ (p.isLt.trans_le bs |>.trans (Nat.lt_succ_self _)) (u.isLt.le.trans ns))
theorem uniform_ (F:Family 1) (K:Term 1):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀xs,Fields.bits (f (Fields.word xs))=NativeFamilyWindowFile.cells (rows 0 (memory xs) (F.rows (fun _=>xs.length))) (K.eval (fun _=>xs.length)):=by
  obtain ⟨C,e,run_⟩:=NativeFamilyWindowFile.ordinary F K
  exact ⟨_,_,_,C,e,run_,NativeFamilyWindowFile.bytes F K⟩
theorem physical:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (gs:List (Gate n)) (x z:Basis n) (p:Fin gs.length) (u:Fin n),
    let size:=(write gs x z).length;let s:=Fields.word (write gs x z)
    Holds (width size) (result size p.val u.val) (memory (Fields.bits (f s))) ((prepared (gs.take (p.val+1)) x).2.mat u):=by
  obtain ⟨D,o,f,C,e,run_,export_⟩:=uniform_ fileProgram (limit L)
  refine ⟨D,o,f,C,e,run_,?_⟩;intro n gs x z p u
  let bs:=write gs x z;let size:=bs.length;let v:=fun _:Fin 1=>size
  dsimp only;rw [export_]
  exact below _ _ _ _ _ _ (compiled gs x z p u) (cell_file _ _) (span_ gs x z p u)
#print axioms physical
end Paper7.QuantumMatrixPass
