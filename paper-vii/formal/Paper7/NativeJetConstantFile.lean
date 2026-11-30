import Paper7.NativeJetZero
import Paper7.AlgebraPermissionJetRingOne
import Paper7.NativeJetArrayFile
import Paper7.AlgebraPermissionExposedSliceFile

/-! The full zero or unit coordinate word is physically generated
from its dimensions, including every occupied zero coordinate. -/
namespace Paper7.NativeJetConstantFile
open NativeBinary PermissionJetRingRegisters PermissionCoordinateInput Polynomial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

def params (w ell n:ℕ) (b:Bool):Fin 4→ℕ:=![w,ell,n,b.toNat]
def degreeT:Term 4:=(Term.var 2).plus (.constant 1)
def sizeT:Term 4:=NativeJetStore.sizeT (.var 0) (.var 1) degreeT
def destT:Term 4:=(Term.var 0).plus (.constant 1)
def program:Family 4:=.branch (.var 3) (.constant 0)
  (zeroTemplate sizeT destT)
  (PermissionJetSeedFile.fullT (.var 0) ((Term.var 1).times degreeT) (.constant 0) destT)

theorem written (w ell n:ℕ) (b:Bool) (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1):
    let v:=params w ell n b
    view (rows 0 (memory []) (program.rows v)) (destT.eval v) (sizeT.eval v)=
      xBlock w ell (n+1) (array f hm degree (if b then (1:AlgebraWord f w ell) else 0)):=by
  let v:=params w ell n b
  have size:sizeT.eval v=NativeJetStore.size w ell (n+1):=by
    simp only [sizeT,NativeJetStore.sizeT,Term.times_value]
    rfl
  dsimp only
  rw [size]
  change view _ (w+1) _=_
  apply NativeJetArrayFile.represented
  cases b
  · change rep f hm degree (rows 0 (memory []) ((zeroTemplate sizeT destT).rows (params w ell n false))) (w+1) 0
    rw [zero_template,size]
    exact (NativeJetZero.initialized f hm degree w ell (w+1) (memory [])).2
  · change rep f hm degree (rows 0 (memory [])
      ((PermissionJetSeedFile.fullT (.var 0) ((Term.var 1).times degreeT) (.constant 0) destT).rows (params w ell n true))) (w+1) 1
    rw [PermissionJetSeedFile.printed]
    have count:((Term.var (k:=4) 1).times degreeT).eval (params w ell n true)=ell*(n+1):=by
      rw [Term.times_value]
      rfl
    rw [count]
    exact (PermissionJetRingOne.initialized f hm degree w ell 0 (w+1) (memory []) (by omega)).2

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,
    PrintsWithin D o F (fun N=>A*(N+1)^e) ∧
    ∀w ell n b,∀(f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) (degree:f.natDegree=n+1),
      Fields.bits (F (RawFamily.binarySource (by decide:4≤252) (params w ell n b) []))=
        xBlock w ell (n+1) (array f hm degree (if b then (1:AlgebraWord f w ell) else 0)):=by
  obtain ⟨D,o,F,A,e,time,out⟩:=PermissionExposedSliceFile.ordinary program (by decide:4≤252) destT sizeT
  exact ⟨D,o,F,A,e,time,fun w ell n b f hm degree=>(out (params w ell n b) []).trans (written w ell n b f hm degree)⟩

end Paper7.NativeJetConstantFile
#print axioms Paper7.NativeJetConstantFile.ordinary
