import Paper7.NativeValueProbeRowInput
import Paper7.NativeValueProbeLiteral
import Paper7.NativeJetArrayFile
import Paper7.AlgebraPacketReduction

/-! Run the original full matrix-row program on its printed arguments,
read back the complete ring register, and apply the independent Y bit.
The result reduces the original integral row at this point's p_t. -/
noncomputable section
namespace Paper7.NativeValueOracle.ProbeRow
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsActive.History NativeDfsLeaf.RingFiles NativeBinary
open NativeDfsLagrange.Original PermissionJetRingRegisters PermissionModulusSchedule NativePackets NativeNetwork
open WordSimulation.MultiTape CounterCode.Stmt.Emitter CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators
attribute [local irreducible] Prints PermissionModulusLift.lifted
set_option maxHeartbeats 900000
set_option Elab.async false
theorem payload (q:ModeSample.At):
    (arg q).payload=PermissionJetInverseSource.file (arg q).ell (array (arg q).f (arg q).hm (arg q).deg (arg q).node) (arg q).coeffs:=by
  unfold Probe.Data.payload NativePacketPublicSource.payloadFile Probe.Data.arg
  rw [RingEquiv.apply_symm_apply];rfl

theorem argument (q:ModeSample.At):q.level.φ q.t (q.level.arg q.j.val)=(arg q).node:=by
  let f:=PermissionModulusLift.lifted q.level.s.scale;let e:=degree q.level.s.scale
  change Placed.reduceAt f (q.level.w q.t) q.level.z.ell (NativeDfsProbe.Integral.liftPoint f q.level.z.ell e q.j.val)=
    NativeDfsProbe.node f (n0 q.level.s.scale+1) (q.level.w q.t) q.level.z.ell q.j.val
  rw [←dim];exact Placed.probe_value f _ _ _ _ (arg q).fits

theorem map_row {A R:Type} [CommRing A] [CommRing R] (π:A→+*R) (κ:TruncatedProbeMenu.Base→+*A)
    {a P:ℕ} (g:Layout a P) (t:FinitePrecision.Word (a+1)) (z:A) (b:Fin P) (x:Fin (g.cols b)→Bool) (i:Fin (g.rows b)):
    π (form g (weights g t z) b x i)=form g (weights g t (π z)) b x i:=by
  unfold form;rw [map_sum];apply Finset.sum_congr rfl;intro j _
  by_cases h:x j=true
  · rw [if_pos h,if_pos h];exact NativeReduction.kernel π κ _ _ _ _
  · rw [if_neg h,if_neg h,map_zero]

def row (r:Edge):Element (At r).level.s.scale ((At r).level.w (At r).t) (At r).level.z.ell:=
  form (G r) (weights (G r) (At r).t.val (arg (At r)).node) (p r)
    ((colEquiv (F r) (ProbeDirect.cut r.1).1) (p r)) (i r)
theorem reduced (r:Edge):(At r).level.φ (At r).t (ProbeDirect.rowForm r.1 r.2)=row r:=by
  let q:=At r
  exact (map_row (q.level.φ q.t) (algebraMap TruncatedProbeMenu.Base q.level.ring) (G r) q.t.val
    (q.level.arg q.j.val) (p r) ((colEquiv (F r) (ProbeDirect.cut r.1).1) (p r)) (i r)).trans
      (congrArg (fun z=>form (G r) (weights (G r) q.t.val z) (p r) ((colEquiv (F r) (ProbeDirect.cut r.1).1) (p r)) (i r)) (argument q))

def env (r:Edge):Fin 7→ℕ:=let q:=At r;![q.level.w q.t,q.level.z.ell,(arg q).n,q.level.s.a,2^q.level.s.a,q.t.val.val,columns r]
theorem header (j:Fin 7):Prints request (fun r=>tally (env r j)):=by
  fin_cases j
  · exact point_.then_ (ProbeRaised.width.reindex At)
  · exact point_.then_ ((ProbeRaised.field_ 7).reindex At)
  · let v:=fun r:Edge=>((At r).level.q (At r).t).visit (At r).j
    have call:Prints request (fun r=>(v r).file):=(point_.first.second.both (constant request [])).both point_.second
    exact call.then_ (Visit.modDegree.reindex v)
  · exact point_.then_ ((ProbeSlots.at_field 1).reindex At)
  · exact point_.then_ ((ProbeSlots.at_field 2).reindex At)
  · exact point_.first.second.second
  · exact length_

def start:Term 7:=NativeMatrixRow.accumulatorT (.var 0) (.var 1) (.var 2) (.var 3) (.var 6)
def countT:Term 7:=NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1))
theorem base_value (v:Fin 7→ℕ):start.eval v=NativeMatrixRow.accumulator (v 0) (v 1) (v 2) (v 3) (v 6):=by
  simp only [start,NativeMatrixRow.accumulatorT,NativeMatrixRow.dataBaseT,NativeMatrixRow.flagBaseT,
    NativeOriginalMatrix.payloadT,Term.plus,Term.times_value,Term.eval,Bin.eval,NativeMatrixRow.accumulator,NativeMatrixRow.dataBase]
theorem size_value (v:Fin 7→ℕ):countT.eval v=NativeJetStore.size (v 0) (v 1) (v 2+1):=by
  simp only [countT,NativeJetStore.sizeT,Term.times_value,Term.plus,Term.eval,Bin.eval,NativeJetStore.size]

theorem original:Prints request (fun r=>block (At r).level.s.scale ((At r).level.w (At r).t) (At r).level.z.ell (row r)):=by
  have source:=frame request (by decide:7≤252) env input header complete
  obtain ⟨D,o,F,A,c,clk,out⟩:=PermissionExposedSliceFile.ordinary NativeMatrixRow.machineFamily (by decide:7≤252) start countT
  apply source.raw clk;intro r;apply (out (env r) (input r)).trans;rw [base_value,size_value]
  let q:=At r;let z:=arg q
  have val_:=NativeMatrixRow.source_output z.f z.hm z.deg (G r) q.t.val (p r) (i r) (cols r) (flag r) z.node
  dsimp only at val_
  have sourceEq:NativeMatrixRow.sourceFile q.level.s.a ((G r).rowSlot (p r) (i r)).val
      (fun j=>((G r).colSlot (p r) (cols r j)).val) (flag r)
      (PermissionJetInverseSource.file z.ell (array z.f z.hm z.deg z.node) z.coeffs)=input r:=
    congrArg (fun b=>NativeMatrixRow.sourceFile q.level.s.a ((G r).rowSlot (p r) (i r)).val
      (fun j=>((G r).colSlot (p r) (cols r j)).val) (flag r) b) (payload q).symm
  let addr:=NativeMatrixRow.accumulator z.w z.ell z.n q.level.s.a (columns r)
  let action:=fun (b:Files.Word) (x:AlgebraWord z.f z.w z.ell)=>rep z.f z.hm z.deg (Interpreter.rows 0 (memory b) (NativeMatrixRow.machineFamily.rows (env r))) addr x
  have run_:action (input r) (row r):=(congrArg₂ action sourceEq (sum r (weights (G r) q.t.val z.node))).mp val_
  have bytes:=NativeJetArrayFile.represented z.f z.hm z.deg _ _ (row r) run_
  apply bytes.trans
  change PermissionCoordinateInput.xBlock _ _ (n0 q.level.s.scale+1) _=PermissionCoordinateInput.xBlock _ _ (degree q.level.s.scale) _
  rw [dim];rfl

theorem affine_file:Prints request (fun r=>block (At r).level.s.scale ((At r).level.w (At r).t) (At r).level.z.ell
    ((At r).level.φ (At r).t (ProbeDirect.affine r.1 r.2))):=by
  let s:=fun r:Edge=>(At r).level.s.scale;let w:=fun r:Edge=>(At r).level.w (At r).t;let ell:=fun r:Edge=>(At r).level.z.ell
  have ext:Prints request (fun r=>tally (degree (s r))):=point_.then_ ((ProbeRaised.source.then_
    (Rooted.extension.reindex (fun q=>(ProbeRaised.atPoint q).r))).reindex At)
  apply (ProbeLiteral.computed s w ell row (fun r=>(ProbeDirect.cut r.1).2 r.2) request (header 0) (header 1) ext y_file original).congr
  intro r;apply congrArg (block _ _ _);unfold ProbeDirect.affine
  cases h:(ProbeDirect.cut r.1).2 r.2 <;>simp only [Bool.false_eq_true,if_false,if_true,map_sub,map_one,reduced]
end Paper7.NativeValueOracle.ProbeRow
#print axioms Paper7.NativeValueOracle.ProbeRow.original
#print axioms Paper7.NativeValueOracle.ProbeRow.affine_file
