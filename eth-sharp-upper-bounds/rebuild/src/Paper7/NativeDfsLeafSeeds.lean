import Paper7.NativeDfsLeafRingFiles
import Paper7.NativeJetZero
import Paper7.AlgebraPermissionJetRingOne
/-! Compute both complete neutral words from the root-scale modulus
and actual working widths. The ordinary input contains only the
three dimensions; no stored unit, zero, or field modulus is assumed. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.Seed
open NativeBinary NativeDfsLeaf.RingFiles NativeDfsLagrange NativeDfsLagrange.Original
open NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open PermissionModulusSchedule PermissionJetRingRegisters PermissionCoordinateInput
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def field:Term 5:=(Term.var 2).plus (.constant 1)
def count:Term 5:=(Term.var 1).times field
def size_:Term 5:=NativeJetStore.sizeT (.var 0) (.var 1) field
def kernel (one:Bool):Family 5:=if one then PermissionJetSeedFile.fullT (.var 0) count (.constant 0) (.var 0) else
  zeroTemplate size_ (.var 0)

theorem written (one:Bool) (s w ell:ℕ) (m:ℤ→Bool):
    let v:Fin 5→ℕ:=![w,ell,n0 s,0,0]
    view (rows 0 m ((kernel one).rows v)) w (size_.eval v)=block s w ell (if one then 1 else 0):=by
  let f:=PermissionModulusLift.lifted s;let hm:=PermissionModulusLift.monic s;let de:=real_degree s
  let v:Fin 5→ℕ:=![w,ell,n0 s,0,0];let d:=n0 s+1
  have dim_:field.eval v=d:=rfl
  have num:count.eval v=ell*d:=by rw [count,Term.times_value,dim_];rfl
  have sz:size_.eval v=NativeJetStore.size w ell d:=by rw [size_,NativeJetStore.sizeT,Term.times_value,Term.times_value,dim_];rfl
  dsimp only;change view _ w (size_.eval v)=_
  cases one with
  | true=>
    rw [kernel,if_pos rfl,if_pos rfl,PermissionJetSeedFile.printed,num,sz]
    have h:=PermissionJetRingOne.initialized f hm de w ell 0 w m (by omega)
    have all_:=NativeJetArrayFile.represented f hm de _ w 1 h.2
    simpa only [RingFiles.block,dim s] using all_
  | false=>
    rw [kernel,if_neg (by decide:false≠true),if_neg (by decide:false≠true),zero_template,sz]
    have h:=NativeJetZero.initialized f hm de w ell w m
    have all_:=NativeJetArrayFile.represented f hm de _ w 0 h.2
    simpa only [RingFiles.block,dim s] using all_

theorem ordinary (one:Bool):∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀s w ell,Fields.bits (F (RawFamily.binarySource (by decide:5≤252) (params s w ell 0 0) []))=
      block s w ell (if one then 1 else 0):=by
  obtain ⟨D,d,F,A,e,first,prepare⟩:=original_source
  obtain ⟨R,r,G,B,h,second,seed⟩:=PermissionExposedSliceFile.ordinary (kernel one) (by decide:5≤252) (.var 0) size_
  obtain ⟨C,k,actual⟩:=NativeGraphProgram.composed first second
  refine ⟨_,_,_,C,k,actual,?_⟩;intro s w ell
  let zeros:=fun _:ℕ=>(0:Element s w ell)
  let xs:=source _ (PermissionModulusLift.monic s) (real_degree s) 0 zeros
  have started:=prepare s w ell 0 0 zeros
  change F (RawFamily.binarySource (by decide:5≤252) (params s w ell 0 0) [])=_ at started
  change Fields.bits (G (F _))=_;rw [started]
  exact (seed ![w,ell,n0 s,0,0] xs).trans (written one s w ell (memory xs))

end Paper7.NativeDfsLeaf.Seed
#print axioms Paper7.NativeDfsLeaf.Seed.ordinary
