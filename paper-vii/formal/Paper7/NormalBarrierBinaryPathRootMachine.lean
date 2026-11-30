import Paper7.NormalBarrierBinaryPathRoute
import Paper7.NormalBarrierBinaryPathSourceSize
/-! Merge all physical cases into one actual historical B_{1,1}
entry machine. A genuinely private inherited row carries the old
private-mask cost. Every newly created row has the polynomial bound
in the bit length of the input DAG plus the witness count. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsLeaf NativeValueOracle
open Geometry NativePorts BitPath QuadraticVerifier
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
def oldOrNew (v:Visit):=decide (beginTap v.x≤v.i.val)
theorem chooseFile:Prints Visit.raw (fun v=>[oldOrNew v]):=ChoiceGrid.compare firstTap idNum
theorem old_class (p:Old):oldOrNew p.visit=false:=decide_eq_false (Nat.not_le.mpr p.v.isLt)
theorem new_class (p:AddedVisits):oldOrNew (asAdded p)=true:=decide_eq_true (added.inside p).1
theorem covered (v:Visit):
    (∃a:Old,v=a.visit ∧ oldOrNew v=false)∨∃a:AddedVisits,v=asAdded a ∧ oldOrNew v=true:=by
  rcases v with ⟨x,j,σ⟩
  let P:=fun a:Visit=>(∃t:Old,a=t.visit ∧ oldOrNew a=false)∨∃t:AddedVisits,a=asAdded t ∧ oldOrNew a=true
  have L (u:Vertex x.a):P (Left.visit ⟨x,vertex x.a u,σ⟩):=by
    rcases u with a|i|g|last
    · let t:Old:=⟨x,a,σ⟩;exact .inl ⟨t,rfl,old_class t⟩
    · let t:AddedVisits:=.inl ⟨x,i,σ⟩;exact .inr ⟨t,rfl,new_class t⟩
    · let t:AddedVisits:=.inr (.inl ⟨x,g,σ⟩);exact .inr ⟨t,rfl,new_class t⟩
    · cases last with
      | false=>let t:AddedVisits:=.inr (.inr (.inl ⟨x,σ⟩));exact .inr ⟨t,rfl,new_class t⟩
      | true=>let t:AddedVisits:=.inr (.inr (.inr (.inl ⟨x,σ⟩)));exact .inr ⟨t,rfl,new_class t⟩
  have R (e:Wire x.a):P (Right.visit ⟨x,wire x.a e,σ⟩):=by
    let t:AddedVisits:=.inr (.inr (.inr (.inr ⟨x,e,σ⟩)));exact .inr ⟨t,rfl,new_class t⟩
  change P ⟨x,j,σ⟩
  refine Fin.addCases (fun i=>?_) (fun i=>?_) j
  · simpa only [Equiv.apply_symm_apply] using L ((vertex x.a).symm i)
  · simpa only [Equiv.apply_symm_apply] using R ((wire x.a).symm i)
theorem universal:DensePacketRing.Timed Visit.raw result gas:=
  DensePacketRing.Timed.partition oldOrNew chooseFile Old.visit asAdded gas_pos Old.machine
    (DensePacketRing.Timed.from_prints added.file (fun a=>gas_pos (asAdded a))) covered
theorem native_bytes (v:Visit):PermissionCoordinateInput.words v.x.graph.p v.x.graph.ell
    ((sourceProblem v.x).entry v.i v.q.ports)=result v:=by
  let z:=visitValue v
  change NativeBinary.encode 1 z++[]=[RankReduction.Tape.bit z]
  rw [List.append_nil,Scalar.encoded]
theorem metered:
    ∃D:Decider,∃o:Fin D.k,∃A d:ℕ,∀v:Visit,
      let P:=A*(extent v.x+1)^d
      ∃t≤gas v*P,FileCall.Returns D o (Fields.word v.raw) (Fields.word (result v)) t P:=by
  obtain ⟨D,o,F,f,run⟩:=universal
  obtain ⟨C,c,cap⟩:=request_bytes
  have poly:PolyBound (fun n:ℕ=>F*(C*(n+1)^c)^f):=
    (PolyBound.constant F).mul (((PolyBound.constant C).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow c)).pow f)
  obtain ⟨A,d,price⟩:=poly
  refine ⟨D,o,A,d,fun v=>?_⟩
  have p:F*(v.raw.length+1)^f≤A*(extent v.x+1)^d:=(Nat.mul_le_mul_left F (Nat.pow_le_pow_left (cap v) f)).trans (price _)
  obtain ⟨t,h,ret⟩:=run v
  exact ⟨t,h.trans (Nat.mul_le_mul_left (gas v) p),space_mono ret p⟩
theorem valid:
    ∃D:Decider,∃o:Fin D.k,∃A d:ℕ,∀x:Experiment,
      let P:=A*(extent x+1)^d
      (sourceProblem x).valid D o ((2^hiddenBound x+1)*P) P:=by
  obtain ⟨D,o,A,d,run⟩:=metered
  refine ⟨D,o,A,d,fun x σ i=>?_⟩
  let v:Visit:=⟨x,i,σ⟩
  obtain ⟨t,h,ret⟩:=run v
  rw [←native_bytes v] at ret
  exact ⟨t,h.trans (Nat.mul_le_mul_right _ (gas_cap v)),ret⟩
theorem added_gas (a:AddedVisits):gas (asAdded a)=1:=by
  exact dif_neg (Nat.not_lt.mpr (added.inside a).1)
theorem new_clock:
    ∃D:Decider,∃o:Fin D.k,∃A d:ℕ,∀a:AddedVisits,
      let v:=asAdded a
      let P:=A*(extent v.x+1)^d
      ∃t≤P,FileCall.Returns D o (Fields.word v.raw) (Fields.word (result v)) t P:=by
  obtain ⟨D,o,A,d,run⟩:=metered
  refine ⟨D,o,A,d,fun a=>?_⟩
  simpa only [added_gas,one_mul] using run (asAdded a)
end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.valid
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.new_clock
