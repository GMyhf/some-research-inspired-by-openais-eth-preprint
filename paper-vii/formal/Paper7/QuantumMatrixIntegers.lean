import Paper7.QuantumMatrixOrdinaryFile
import Paper7.NativeHermiteOriginFile

/-! Read the returned signed integer coefficients without overflow,
at every chronological date and on every wire, including untouched
identity entries. The signed decoder uses the original word bits. -/
namespace Paper7.QuantumMatrixPass
open QuantumCircuit QuantumFrontier QuantumNetwork QuantumCircuitFile QuantumCyclotomic QuantumPolynomial QuantumMatrixBlocks
open NativeBinary WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem fits_ (gs:List (Gate n)) (x z:Basis n) (p:Fin gs.length) (u:Fin n) (y b:Bool) (i:Fin 4):
    let size:=(write gs x z).length;let a:=coords ((prepared (gs.take (p.val+1)) x).2.mat u y b) i
    2*a.natAbs<2^(width size):=by
  let size:=(write gs x z).length;let pre:=gs.take (p.val+1);let v:=(prepared pre x).2.mat u y b
  have bound_:height v≤2^pre.length:=by simpa only [Nat.zero_add] using QuantumDoubledPolynomial.unfinished pre 0 0 (QuantumNetwork.start x) (fun _ a b=>identity_height a b) u y b
  have coord:(coords v i).natAbs≤height v:=by fin_cases i <;>simp [coords,height] <;>omega
  have nle:pre.length≤size:=(List.length_take_le ..).trans (p.isLt.trans_le (bounds gs x z).2)
  have le_:pre.length+1<width size:=by unfold width;omega
  have h:=Nat.pow_lt_pow_right (show 1<2 by decide) le_
  rw [pow_succ] at h;change 2*(coords v i).natAbs<2^(width size);exact (Nat.mul_le_mul_left 2 (coord.trans bound_)).trans_lt (by simpa only [Nat.mul_comm 2] using h)
theorem signed_file:∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun l=>C*(l+1)^e) ∧
    ∀(n:ℕ) (gs:List (Gate n)) (x z:Basis n) (p:Fin gs.length) (u:Fin n) (y b:Bool) (i:Fin 4),
      let size:=(write gs x z).length;let w:=width size
      let a:=result size p.val u.val+QuantumMatrixProgram.position y b i*w
      NativeHermiteMachine.Coefficients.readSigned w (view (memory (Fields.bits (f (Fields.word (write gs x z))))) a w)=
        coords ((prepared (gs.take (p.val+1)) x).2.mat u y b) i:=by
  obtain ⟨D,o,f,C,e,clock,values⟩:=physical;refine ⟨D,o,f,C,e,clock,?_⟩;intro n gs x z p u y b i
  dsimp only;rw [values n gs x z p u y b i]
  exact NativeHermiteMachine.Coefficients.read_word _ _ (fits_ gs x z p u y b i)
#print axioms signed_file
end Paper7.QuantumMatrixPass
