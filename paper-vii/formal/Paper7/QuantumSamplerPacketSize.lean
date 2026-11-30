import Paper7.QuantumSamplerEntryTrace
import Paper7.QuantumPrimeWholeExecution

/-! Byte bounds on the actual saved ordinary feedback records. Only
the unresolved local coin prefix grows; all marginal files are bounded
in the original gate-and-boundary length, independently of those coins. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl NativeDfsControl.Files QuantumMassStage QuantumKernelRequest QuantumSurd
open NativeBinary QuantumPrimeRoot NativeIntegerPolynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def rawSize (i:Source):=(QuantumLocalArchive.raw i).length
def Packet.original:Packet→Source | .fresh_ f=>f.i | .coin u=>u.2.i
def Packet.depth:Packet→ℕ | .fresh_ _=>0 | .coin u=>u.2.bits.length
theorem inputs (i:Source):i.n≤rawSize i ∧ QuantumTrialSource.budget i.gs≤6*rawSize i:=by
  constructor
  · change i.n≤(QuantumCircuitFile.write i.gs i.x i.z).length;rw [QuantumCircuitFile.length_];omega
  · exact QuantumTrialSource.measured i.gs i.x i.z
theorem four_size (w:ℕ) (c:Fin 4→ℤ):(NativeMonicHorner.coefficients w 3 c).length=4*w:=by
  rw [QuantumMassStage.four];simp only [List.length_append,encode_length];omega
theorem nums_size (k:ℕ) (p:Pair):(nums k p).length=6*k+5:=by
  rw [nums,NativeDfsLeaf.Product.pair_size,four_size];simp only [tally,List.length_replicate];omega
theorem stage_size (z:Live):z.stage.file.length=20*QuantumTrialSource.budget z.i.gs+2*z.bits.length+36:=by
  simp only [Live.stage,live,Stage.file,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,nums_size];omega
theorem node_size (z:Frame):z.file.length≤50*(rawSize z.i+1):=by
  have data_:=inputs z.i;have pre:=z.within
  change (pair (QuantumLocalArchive.raw z.i) (pair z.pre z.mass)).length+3≤_ 
  rw [NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size,Frame.mass,nums_size]
  change (2*rawSize z.i+(2*z.pre.length+(6*(QuantumTrialSource.budget z.i.gs+1)+5)+1)+1)+3≤_
  omega
theorem live_size (z:Live):z.file.length≤150*(rawSize z.i+z.bits.length+1):=by
  have data_:=inputs z.i;have pre:=z.short
  rw [Live.file,NativeDfsLeaf.Product.pair_size,NativeDfsLeaf.Product.pair_size,stage_size]
  change 2*rawSize z.i+(2*z.pre.length+(20*QuantumTrialSource.budget z.i.gs+2*z.bits.length+36)+1)+1≤_
  omega
theorem original_size (p:Packet):p.file.length≤160*(rawSize p.original+p.depth+1):=by
  cases p with
  | fresh_ f=>have sm:=node_size f;change f.file.length≤160*(rawSize f.i+0+1);omega
  | coin u=>
    have sm:=live_size u.2;change u.2.file.length+1+1+1≤160*(rawSize u.2.i+u.2.bits.length+1);omega
theorem child_size (z:Node):z.child.request.source.length≤4*(rawSize z.i+1):=by
  have n_:=(inputs z.i).1
  let j:=z.child.request
  change (pair (QuantumMeasuredSource.bits j.J) (QuantumCircuitFile.write j.gs j.x j.z)).length≤_
  rw [NativeDfsLeaf.Product.pair_size,QuantumMeasuredSource.bits,List.length_ofFn,QuantumCircuitFile.length_]
  change 2*z.i.n+(3*z.i.n+1+z.i.gs.length*(4+2*z.i.n.size))+1≤_
  have src:rawSize z.i=3*z.i.n+1+z.i.gs.length*(4+2*z.i.n.size):=QuantumCircuitFile.length_ ..
  omega
theorem returned_size:∃A a:ℕ,∀z:Node,z.answer.length≤A*(rawSize z.i+1)^a:=by
  obtain ⟨D,d,printed⟩:=(dims_ true).1.computes.size_bound
  have poly_:PolyBound (fun n=>6*(D*(4*(n+1)+1)^d)+2*n+2):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,a,bill⟩:=poly_;refine ⟨A,a,?_⟩;intro z
  let j:=z.child.request
  have cap:=printed j;change (tally (wordWidth true j)).length≤_ at cap;simp only [tally,List.length_replicate] at cap
  have wid:wordWidth true j≤D*(4*(rawSize z.i+1)+1)^d:=cap.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (child_size z) 1) d))
  have gates:QuantumCircuit.denom z.i.gs≤rawSize z.i:=by
    have de:=QuantumCircuitFile.length_ z.i.gs z.i.x z.i.z
    have cnt:QuantumCircuit.denom z.i.gs≤z.i.gs.length :=by
      have each (g:QuantumCircuit.Gate z.i.n):QuantumCircuit.number g≤1:=by
        rw [←(QuantumGateFlags.kinds g).2];exact Bool.toNat_le _
      have all_ (gs:List (QuantumCircuit.Gate z.i.n)):QuantumCircuit.denom gs≤gs.length:=by
        induction gs with
        | nil=>rfl
        | cons g gs ih=>
          have small:=each g;change QuantumCircuit.number g+QuantumCircuit.denom gs≤gs.length+1;omega
      exact all_ _
    have t:z.i.gs.length≤z.i.gs.length*(4+2*z.i.n.size):=Nat.le_mul_of_pos_right _ (by omega)
    change _≤(QuantumCircuitFile.write z.i.gs z.i.x z.i.z).length;omega
  change (pair (tally (wordWidth true j)) (pair (tally (QuantumCircuit.denom z.i.gs)) (NativeMonicHorner.coefficients (wordWidth true j) 3 (QuantumPrimeRoot.result true j)))).length≤_
  simp only [NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,four_size]
  have pay:=bill (rawSize z.i);dsimp only at pay;omega
#print axioms child_size
#print axioms returned_size
end Paper7.QuantumSamplingBranch
end
