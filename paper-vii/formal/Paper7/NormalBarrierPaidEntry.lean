import Paper7.NormalBarrierPaidTime
import Paper7.NormalBarrierEntryCost

/-! D1 with arbitrary actual entry workspace. Only the entry's true
time is in the NB3c hypothesis; no polynomial workspace is assumed. -/
noncomputable section
namespace Paper7.NormalBarrier.EntryCost
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def TimeContract {α:Type} (input:α→TruncatedDirectory.Source) (charge:α→ℕ):Prop:=
  ∃D:Decider,∃o:Fin D.k,∃B b:ℕ,∀a,∃W:ℕ,(input a).problem.valid D o
    ((charge a+1)*(B*((input a).g.source.length+1)^b)) W

theorem TimeContract.run {α:Type} (C c:ℕ) (input:α→TruncatedDirectory.Source)
    (root:∀a,History.RootBounds (input a).g C)
    (cap:∀a,(input a).g.p≤c*((input a).g.s+1))
    (charge:α→ℕ) (entry:TimeContract input charge):
    ∃K,Paid (fun a=>(input a).g.source) (fun a=>(input a).problem.answer)
      (fun a=>(charge a+1)*D1Budget.rounded K (input a).g.s (input a).g.delta):=by
  obtain ⟨D,o,B,b,go⟩:=entry
  obtain ⟨Z,z,J,j,K,run_⟩:=History.timed D o C c
  let local_:=fun n:ℕ=>B*(n+1)^b
  let root_:=fun n:ℕ=>J*(n+1)^j
  have pl:PolyBound local_:=⟨B,b,fun _=>le_rfl⟩
  have pr:PolyBound root_:=⟨J,j,fun _=>le_rfl⟩
  have poly:PolyBound (fun n=>root_ n*(local_ n+1)):=pr.mul (pl.add (PolyBound.constant 1))
  obtain ⟨A,d,pay⟩:=poly
  refine ⟨K,Z,z,A,d,fun a=>?_⟩
  obtain ⟨W,valid⟩:=go a
  let n:=(input a).g.source.length
  let L:=local_ n
  let R:=root_ n
  let G:=charge a+1
  obtain ⟨t,time,ret⟩:=run_ (input a).problem (G*L) W (root a) (cap a) valid
  refine ⟨t,?_,time_space ret⟩
  exact D1Budget.pay (Rate.gain_one K (input a).g.s (input a).g.delta) (Nat.succ_pos _)
    (show (t:ℝ)≤(R:ℝ)*(G*L+1:ℕ)*Rate.gain K (input a).g.s (input a).g.delta from time) (pay n)

end Paper7.NormalBarrier.EntryCost
#print axioms Paper7.NormalBarrier.EntryCost.TimeContract.run
