import Paper7.NativeDfsGroupArithmetic
import Paper7.NativeDfsLagrangeOriginal

noncomputable section
namespace Paper7.NativeDfsGroup
open NativeBinary FinitePrecision NativeDfsRing NativeDfsLagrange WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetRingRegisters PermissionJetProductCell PermissionCoordinateInput Polynomial CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLagrange.Original PermissionModulusSchedule
open scoped Polynomial

def resultSize:Term 5:=NativeJetStore.sizeT (.var 0) (.var 1) (offset (.var 2) 1)
def kernel (times:Bool):Family 5:=program times (.var 0) (.var 1) (.var 2)

theorem file (times:Bool):∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃A e:ℕ,PrintsWithin D o g (fun l=>A*(l+1)^e) ∧
    ∀(s w ell:ℕ) (x y:AlgebraWord (PermissionModulusLift.lifted s) w ell),
      let f:=PermissionModulusLift.lifted s
      Fields.bits (g (RawFamily.binarySource (by decide:5≤252) (params s w ell 2 0) (samples s w ell 2 (pair x y))))=
        xBlock w ell (degree s) (array f (PermissionModulusLift.monic s) (real_degree s) (combine times x y)):=by
  obtain ⟨D,o,g,A,e,first_,input⟩:=original_source
  obtain ⟨M,j,p,B,d,second_,write⟩:=PermissionExposedSliceFile.ordinary (kernel times) (by decide:5≤252) (.constant 0) resultSize
  obtain ⟨C,b,full⟩:=NativeGraphProgram.composed first_ second_
  refine ⟨_,_,_,C,b,full,?_⟩;intro s w ell x y f
  let v:Fin 5→ℕ:=![w,ell,n0 s,2,0];let z:=source f (PermissionModulusLift.monic s) (real_degree s) 2 (pair x y)
  have width:resultSize.eval v=NativeJetStore.size w ell (n0 s+1):=by simp only [resultSize,NativeJetStore.sizeT,Term.times_value];rfl
  have actual:=write v z
  rw [kernel,width] at actual
  change Fields.bits (p (g _))=_
  rw [input s w ell 2 0 (pair x y)]
  apply actual.trans
  have val_:=computed times f (PermissionModulusLift.monic s) (real_degree s) (.var (k:=5) 0) (.var 1) (.var 2) v rfl x y
  exact val_.trans (congrArg (fun E=>xBlock w ell E (array f (PermissionModulusLift.monic s) (real_degree s) (combine times x y))) (dim s).symm)
end Paper7.NativeDfsGroup
#print axioms Paper7.NativeDfsGroup.file
