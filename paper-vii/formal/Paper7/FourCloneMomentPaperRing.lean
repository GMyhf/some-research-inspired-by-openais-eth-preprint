import Paper7.FourCloneMomentTriangleFile
import Paper7.NativeDfsRootCoordinates

/-! Read the first physical word of the literal scheduled source
O/(2^p)[V]/(V) built from the printed irreducible over the odd
localization. Both kinds of native children lie in its natural
integer subring at the specified probe. -/
noncomputable section
namespace Paper7.FourCloneMoment.PaperRing
open NativeDfsLeaf NativeDfsLeaf.RingFiles PermissionJetRingRegisters
open NativeDfsLagrange.Original FinitePrecision Polynomial MainReconstruction
open NativeBinary PermissionCoordinateInput
open scoped Polynomial
abbrev WordAt (s p:ℕ):=Element s p 1
def into (s p:ℕ):TruncatedProbeMenu.Base→+*WordAt s p:=
  (AdjoinRoot.of ((X:(NativeWords.Word (AdjoinRoot (PermissionModulusLift.lifted s)) p)[X])^1)).comp
    ((NativeWords.reduce _ p).comp (AdjoinRoot.of (PermissionModulusLift.lifted s)))
def read (s p:ℕ) (x:WordAt s p):ℕ:=(array _ (PermissionModulusLift.monic s) (real_degree s) x 0 0).val
theorem numeral (s p n:ℕ):read s p (n:WordAt s p)=(n:Word p).val:=by
  unfold read
  let r:Fin 1:=0;let j:Fin (n0 s+1):=0
  change (array _ _ _ (n:WordAt s p) r j).val=_
  rw [component]
  have poly:(n:WordAt s p)=takeJet 1 (C (n:NativeWords.Word (AdjoinRoot (PermissionModulusLift.lifted s)) p)):=by simp
  rw [poly,read_take];change (NativeFinite.coord _ p ((C (n:NativeWords.Word (AdjoinRoot (PermissionModulusLift.lifted s)) p)).coeff 0) j).val=_
  rw [coeff_C_zero,RootWord.scalar];rfl
theorem exact (s p n:ℕ) (room:n<2^p):read s p (n:WordAt s p)=n:=by rw [numeral,ZMod.val_natCast,Nat.mod_eq_of_lt room]
theorem bits (s p:ℕ) (x:WordAt s p):
    let data:=block s p 1 x;NativeBinary.view (NativeBinary.memory data) 0 p=NativeBinary.encode p
      (array _ (PermissionModulusLift.monic s) (real_degree s) x 0 0):=by
  let a:=array _ (PermissionModulusLift.monic s) (real_degree s) x
  let e:=PermissionModulusSchedule.degree s
  have de:0<e:=by have pos:=(PermissionModulusSchedule.bounds s).2.2.1;dsimp [e,PermissionModulusSchedule.degree];omega
  let font:=fun z:ℕ=>a (z/e) (z%e)
  have input:=NativeBinary.memory_view (words p (1*e) font)
  have pos:0<1*e:=by simpa using de
  change NativeBinary.view (NativeBinary.memory (words p (1*e) font)) 0 p=NativeBinary.encode p (a 0 0)
  simpa [font] using (field p (1*e) 0 0 font _ pos input)
end Paper7.FourCloneMoment.PaperRing
#print axioms Paper7.FourCloneMoment.PaperRing.numeral
#print axioms Paper7.FourCloneMoment.PaperRing.bits
