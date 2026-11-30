import Paper7.NativeDfsLagrangeOriginalInput
import Paper7.NativePhysicalActiveGrid
import Paper7.NativeGraphVertexFile

/-! Uniform interpolation at the original parameter scale. The single
ordinary output file contains all retained Taylor arrays, independent
of the auxiliary degree used inside the machine. -/
noncomputable section
namespace Paper7.NativeDfsLagrange.Original
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter
open PermissionModulusSchedule PermissionCompanionPolynomial PermissionJetRingRegisters NativePhysicalSlots.File Polynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

theorem capacity_at (s δ depth m C:ℕ) (large:0<(s/δ).log2) (active:NativePrinted.leafThreshold s (s/δ).log2<m)
    (scale:m≤C*s) (threshold:2*C≤s):
    1+m*(2*2^(NativePrinted.exponent (s/δ).log2 depth)-1)≤2^(degree s):=by
  let E:=edges s;let a:=NativePrinted.exponent (s/δ).log2 depth
  have side:2^a≤m:=(active_grid s δ depth m large active).2.2
  have cnt:2*m≤s*s:=by calc
    2*m≤2*(C*s):=Nat.mul_le_mul_left _ scale
    _=(2*C)*s:=Nat.mul_assoc .. |>.symm
    _≤s*s:=Nat.mul_le_mul_right _ threshold
  have pos:0<m:=(Nat.two_pow_pos a).trans_le side
  have estimate:1+m*(2*2^a-1)≤(2*m)*(2*m):=by
    have up:=Nat.mul_le_mul_left m (show 2*2^a-1≤2*m by omega)
    nlinarith
  have es:s≤E:=Nat.le_max_right _ _
  have num:E≤2^(log_ s):=Nat.le_pow_clog (by decide) _
  have fin_:2^(degree s)=(2^(log_ s))^4:=by unfold PermissionModulusSchedule.degree;rw [Nat.mul_comm,pow_mul]
  apply estimate.trans;rw [fin_]
  calc
    (2*m)*(2*m)≤(s*s)*(s*s):=Nat.mul_le_mul cnt cnt
    _=s^4:=by ring
    _≤(2^log_ s)^4:=Nat.pow_le_pow_left (es.trans num) 4

theorem original:∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃A e:ℕ,PrintsWithin D o g (fun l=>A*(l+1)^e) ∧
    ∀(s w ell N d:ℕ) (_hw:0<w) (_hl:0<ell) (_hn:0<N) (_room:N≤2^(degree s))
       (y:ℕ→AlgebraWord (PermissionModulusLift.lifted s) w ell),
      let f:=PermissionModulusLift.lifted s
      let P:=NativeProbes.interpolate (fun i:Fin N=>NativeDfsProbe.node f (degree s) w ell i.val) (fun i=>y i.val)
      Fields.bits (g (RawFamily.binarySource (by decide:5≤252) (params s w ell N d) (samples s w ell N y)))=
        vectors w ell (degree s) d (fun j=>array f (PermissionModulusLift.monic s) (real_degree s) (P.coeff j)):=by
  obtain ⟨M,o,F,A,b,step,input⟩:=original_source
  obtain ⟨R,r,K,B,c,call_,out⟩:=ordinary
  obtain ⟨J,h,fee⟩:=NativeGraphProgram.composed step call_
  refine ⟨_,_,_,J,h,fee,?_⟩;intro s w ell N d hw hl hn room y
  let f:=PermissionModulusLift.lifted s;let n:=n0 s
  letI:Fact (Irreducible (f.map PermissionCoordinateUnramified.red)):=⟨PermissionModulusLift.irreducible s⟩
  let z:=RawFamily.binarySource (by decide:5≤252) (params s w ell N d) (samples s w ell N y)
  change Fields.bits (K (F z))=_
  rw [show F z=_ from input s w ell N d y]
  have result:=out f (PermissionModulusLift.monic s) n (real_degree s) inferInstance w ell N d hw hl hn ((dim s) ▸ room) y
  exact result.trans (congrArg (fun e=>vectors w ell e d (fun j=>array f (PermissionModulusLift.monic s) (real_degree s)
    ((NativeProbes.interpolate (fun i:Fin N=>NativeDfsProbe.node f e w ell i.val) (fun i=>y i.val)).coeff j))) (dim s).symm)

theorem polynomial:∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃A e:ℕ,PrintsWithin D o g (fun l=>A*(l+1)^e) ∧
    ∀(s w ell N d:ℕ) (_hw:0<w) (_hl:0<ell) (_room:N≤2^(degree s)) (P:(AlgebraWord (PermissionModulusLift.lifted s) w ell)[X])
      (_deg:P.natDegree<N),
      let f:=PermissionModulusLift.lifted s;let y:=fun j=>P.eval (NativeDfsProbe.node f (degree s) w ell j)
      Fields.bits (g (RawFamily.binarySource (by decide:5≤252) (params s w ell N d) (samples s w ell N y)))=
        vectors w ell (degree s) d (fun j=>array f (PermissionModulusLift.monic s) (real_degree s) (P.coeff j)):=by
  obtain ⟨D,o,g,A,h,fee,run_⟩:=original
  refine ⟨D,o,g,A,h,fee,?_⟩;intro s w ell N d hw hl room P degree_
  let f:=PermissionModulusLift.lifted s;let n:=n0 s
  letI:Fact (Irreducible (f.map PermissionCoordinateUnramified.red)):=⟨PermissionModulusLift.irreducible s⟩
  have hs:=NativeDfsProbe.separated f (PermissionModulusLift.monic s) (real_degree s) w ell N hw hl ((dim s) ▸ room)
  have sep:NativeProbes.Separated (fun i:Fin N=>NativeDfsProbe.node f (degree s) w ell i.val):=(dim s) ▸ hs
  let y:=fun j=>P.eval (NativeDfsProbe.node f (degree s) w ell j)
  have result:=run_ s w ell N d hw hl ((Nat.zero_le _).trans_lt degree_) room y
  have eq:=NativeProbes.interpolate_exact _ sep P degree_
  exact result.trans (congrArg (fun Q=>vectors w ell (degree s) d (fun j=>array f (PermissionModulusLift.monic s) (real_degree s) (Polynomial.coeff Q j))) eq)
end Paper7.NativeDfsLagrange.Original
#print axioms Paper7.NativeDfsLagrange.Original.polynomial
#print axioms Paper7.NativeDfsLagrange.Original.capacity_at
