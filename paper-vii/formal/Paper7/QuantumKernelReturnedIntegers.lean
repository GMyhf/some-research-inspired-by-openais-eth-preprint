import Paper7.QuantumKernelOriginalCoordinates
import Paper7.NativeDfsPolynomialFiles

/-! The ordinary returned coefficient words recover the actual signed
integer entries of the original numbered D6 contraction, with no
overflow and an explicit bound in terms of the bare circuit size. -/
noncomputable section
namespace Paper7.QuantumKernelNative
open QuantumCyclotomic QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumPolynomial QuantumDoubledNames
open QuantumKernelRequest QuantumLocalEntries QuantumLocalArchive NativeBinary NativeDfsControl.Files
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
theorem half_small (q:Query false) (side:Bool) (a:Fin (list_ q.i.gs q.i.x q.i.z).length) (i:Fin 4):
    ((coords (halfValue side (list_ q.i.gs q.i.x q.i.z)[a.val] (QuantumNetwork.extend q.σ))) i).natAbs≤2^(q.i.gs.length+1):=by
  let t:=(list_ q.i.gs q.i.x q.i.z)[a.val];let K:=2^(q.i.gs.length+1)
  have lit:((coords (tensor t (QuantumNetwork.extend q.σ))) i).natAbs≤K:=QuantumPolynomial.locals q.i.gs q.i.x q.i.z a q.σ i
  have pos:1≤K:=Nat.two_pow_pos _
  have one_:((coords one) i).natAbs≤K:=by fin_cases i <;>simp [coords,QuantumCyclotomic.one];omega
  change ((coords (halfValue side t _)) i).natAbs≤K
  cases side <;>cases e:t <;>first | exact one_ | simpa only [e] using lit
theorem amp_small (q:Query false) (i:Fin 4):(coordinate false q i).natAbs≤2^(QuantumDoubledPolynomial.localHeight q.i.gs):=by
  have lim:q.i.gs.length+1≤QuantumDoubledPolynomial.localHeight q.i.gs:=by unfold QuantumDoubledPolynomial.localHeight;omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide:0<2) lim)
  rw [coordinate,amplitudeEntries];cases e:finSumFinEquiv.symm q.address with
  | inl a=>exact half_small q true a i
  | inr a=>exact half_small q false a i
theorem renumber {E V:Type*} (e:E≃Fin m) (g:E≃Fin m') (v:V≃Fin n) (p:V≃Fin n') (f:V→(E→Bool)→Fin 4→ℤ) (B:ℕ)
    (bound:∀j s i,(QuantumDoubledOrdered.numbered e v f j s i).natAbs≤B) (j:Fin n') (s:Fin m'→Bool) (i:Fin 4):
    (QuantumDoubledOrdered.numbered g p f j s i).natAbs≤B:=by
  let src:=s∘g;let s':=src∘e.symm
  have old:=bound (v (p.symm j)) s' i
  have eq:s'∘e=src:=by funext k;exact congrArg src (e.symm_apply_apply k)
  rw [QuantumDoubledOrdered.numbered,Equiv.symm_apply_apply,eq] at old;exact old
theorem double_small (q:Query true) (i:Fin 4):(coordinate true q i).natAbs≤2^(QuantumDoubledPolynomial.localHeight q.i.gs):=by
  let E:=Fintype.equivFin (QuantumNetwork.Edge q.i.gs q.i.J);let V:=Fintype.equivFin (QuantumDoubledPolynomial.V q.i.gs q.i.x q.i.z q.i.J)
  let g:=edgeId q.i.gs q.i.J;let p:=QuantumDoubledOrdered.vertices q.i.gs q.i.x q.i.z q.i.J
  let f:=fun j s=>coords (QuantumDoubledPolynomial.localWord q.i.gs q.i.x q.i.z q.i.J s j)
  exact renumber E g V p f _ (QuantumDoubledPolynomial.entries_small q.i.gs q.i.x q.i.z q.i.J) q.address q.σ i
theorem fits (s:Bool) (q:Query s) (i:Fin 4):2*(coordinate s q i).natAbs<2^(QuantumMatrixPass.width (length q.i)):=by
  let h:=QuantumDoubledPolynomial.localHeight q.i.gs;let w:=QuantumMatrixPass.width (length q.i)
  have bound:(coordinate s q i).natAbs≤2^h:=by cases s with | false=>exact amp_small q i | true=>exact double_small q i
  have size:q.i.gs.length≤length q.i:=(ready q).count
  have room:h+1<w:=by unfold h w QuantumDoubledPolynomial.localHeight QuantumMatrixPass.width;omega
  have step:2*(coordinate s q i).natAbs≤2^(h+1):=by rw [pow_succ];omega
  exact step.trans_lt (Nat.pow_lt_pow_right (by decide:1<2) room)
theorem original_file (s:Bool):∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃C e:ℕ,PrintsWithin D o f (fun n=>C*(n+1)^e) ∧
    ∀q:Query s,let w:=QuantumMatrixPass.width (length q.i);let out:=Fields.bits (f (Fields.word q.source))
    out=NativeMonicHorner.coefficients w 3 (coordinate s q) ∧
    ∀j:Fin 4,NativeHermiteMachine.Coefficients.readSigned w (view (memory out) (j.val*w) w)=coordinate s q j:=by
  obtain ⟨D,o,f,C,e,clock,res⟩:=physical s;refine ⟨D,o,f,C,e,clock,?_⟩;intro q
  let w:=QuantumMatrixPass.width (length q.i);let out:=Fields.bits (f (Fields.word q.source))
  have eq:out=QuantumLocalArithmetic.words w (packet s q).value:=by simpa only [out,Fields.bits_word] using congrArg Fields.bits (res q)
  have of_:out=NativeMonicHorner.coefficients w 3 (coordinate s q):=eq.trans (congrArg (NativeMonicHorner.coefficients w 3) (correct s q))
  refine ⟨of_,?_⟩;intro j
  have all_:view (memory out) 0 (QuantumLocalArithmetic.words w (packet s q).value).length=QuantumLocalArithmetic.words w (packet s q).value:=by rw [←eq];exact memory_view _
  have field_:=QuantumLocalArithmetic.part w 0 (packet s q).value (memory out) all_ j
  rw [Nat.zero_add,correct] at field_;rw [field_];exact NativeHermiteMachine.Coefficients.read_word w _ (fits s q j)
theorem space (s:Bool):Computes (Query.source (s:=s)) (fun q=>NativeMonicHorner.coefficients (QuantumMatrixPass.width (length q.i)) 3 (coordinate s q)):=(original s).computes
#print axioms original_file
#print axioms space
end Paper7.QuantumKernelNative
end
