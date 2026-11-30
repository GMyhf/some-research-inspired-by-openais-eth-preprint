import Paper7.QuantumPairTableHistory
import Paper7.QuantumMatrixIntegers

/-! On the original bare gate file the ordinary output table spells
the exact signed integer at every address of each actual two-wire
gate, including the square-root-of-two idle block of CH. -/
namespace Paper7.QuantumPairTable
open QuantumGates QuantumFrontier QuantumCircuit QuantumCircuitFile QuantumGateBytes QuantumGateWalk QuantumGateLiterals
open QuantumCyclotomic QuantumPolynomial NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem protect (gs:List (Gate n)) (x z:Basis n) (t:Fin gs.length) (g:Double) (m q:ℤ→Bool)
    (given:At (write gs x z).length t.val g m) (same:agree ((top (.var 0)).eval (fun _:Fin 1=>(write gs x z).length)) q m):
    At (write gs x z).length t.val g q:=by
  let l:=(write gs x z).length
  have finish:(top (.var 0)).eval (fun _:Fin 1=>l)=first_ l (l+1):=pos .. 
  have small:t.val+1≤l+1:=Nat.succ_le_succ (t.isLt.le.trans (QuantumMatrixPass.bounds gs x z).2)
  intro a b c d i;have fit:=space l t.val a b c d i
  have ord:first_ l (t.val+1)≤first_ l (l+1):=Nat.add_le_add_left (Nat.mul_le_mul_left 200 small) l
  exact (below_view m q _ _ _ same (finish.symm ▸ fit.trans ord)).trans (given ..)
theorem found (gs:List (Gate n)) (x z:Basis n) (t:Fin gs.length) (a b:Fin n) (h:a≠b) (g:Double)
    (gate:gs[t.val]?=some (.double a b h g)):
    let bs:=write gs x z;let l:=bs.length;let m:=memory bs;let v:=fun _:Fin 1=>l
    At l t.val g (rows 0 m (data.rows v)):=by
  let bs:=write gs x z;let l:=bs.length;let v:=fun _:Fin 1=>l
  have same:=QuantumGateWalk.unwrapped gate_ (top (.var 0)) gs x z (by
    dsimp only;intro i m j hj
    have old:=(written l i.val n.size gs[i.val] m).1
    exact old j (hj.trans_le (Nat.le_add_right l (200*i.val))))
  exact protect gs x z t g _ _ (history gs x z gs.length le_rfl t a b h g gate) same
theorem integer_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (gs:List (Gate n)) (x z:Basis n) (t:Fin gs.length) (u v:Fin n) (h:u≠v) (g:Double),
    gs[t.val]?=some (.double u v h g)→∀(a b c d:Bool)(i:Fin 4),
    let l:=(write gs x z).length;let m:=memory (Fields.bits (f (Fields.word (write gs x z))))
    NativeHermiteMachine.Coefficients.readSigned width (view m (first_ l t.val+width+pairPos a b c d i*width) width)=
        coords (pair g (a,b) (c,d)) i:=by
  obtain ⟨D,o,f,C,e,run_,printed⟩:=QuantumMatrixPass.uniform_ data (top (.var 0))
  refine ⟨D,o,f,C,e,run_,?_⟩;intro n gs x z t u v h g event a b c d i
  dsimp only;rw [printed]
  have p:=protect gs x z t g _ _ (found gs x z t u v h g event) (QuantumMatrixPass.cell_file _ _)
  rw [p a b c d i]
  have lim:=pair_height g (a,b) (c,d)
  have below (z:Word):(coords z i).natAbs≤height z:=by fin_cases i <;>simp [coords,height] <;>omega
  apply NativeHermiteMachine.Coefficients.read_word
  have bounded:=(below _).trans lim;change 2*_ < 8;omega
#print axioms integer_file
end Paper7.QuantumPairTable
