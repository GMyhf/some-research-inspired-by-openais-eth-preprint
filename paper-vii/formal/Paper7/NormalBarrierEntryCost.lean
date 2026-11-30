import Paper7.NormalBarrierTruncatedRoot

/-! The general T_ent contract requires an actual ordinary entry
transducer on every original port assignment. Its full coefficient
return, time and visited space are premises; no existence bit or
unpriced value oracle substitutes for this local computation. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.EntryCost
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem ordinary {α : Type} (C c : ℕ) (input : α→TruncatedDirectory.Source)
    (root : ∀a,History.RootBounds (input a).g C)
    (cap : ∀a,(input a).g.p≤c*((input a).g.s+1))
    (charge : α→ℕ) (D : Decider) (o : Fin D.k) (B b : ℕ)
    (entry : ∀a,(input a).problem.valid D o
      ((charge a+1)*(B*((input a).g.source.length+1)^b))
      (B*((input a).g.source.length+1)^b)) :
    ∃K,DensePacketRing.Timed (fun a=>(input a).g.source)
      (fun a=>(input a).problem.answer)
      (fun a=>(charge a+1)*D1Budget.rounded K (input a).g.s (input a).g.delta) := by
  obtain ⟨Z,z,J,j,K,run_⟩:=History.timed D o C c
  let local_:=fun n:ℕ=>B*(n+1)^b
  let root_:=fun n:ℕ=>J*(n+1)^j
  have pl:PolyBound local_:=⟨B,b,fun _=>le_rfl⟩
  have pr:PolyBound root_:=⟨J,j,fun _=>le_rfl⟩
  have poly:PolyBound (fun n=>root_ n*(local_ n+1)+root_ n+4096*local_ n):=
    ((pr.mul (pl.add (PolyBound.constant 1))).add pr).add ((PolyBound.constant 4096).mul pl)
  obtain ⟨A,d,pay⟩:=poly
  refine ⟨K,Z,z,A,d,?_⟩
  intro a
  let n:=(input a).g.source.length
  let L:=local_ n
  let R:=root_ n
  let G:=charge a+1
  let q:=D1Budget.rounded K (input a).g.s (input a).g.delta
  obtain ⟨t,time,ret⟩:=run_ (input a).problem (G*L) L (root a) (cap a) (entry a)
  have bound:R*(L+1)+R+4096*L≤A*(n+1)^d:=pay n
  have natural:t≤(G*q)*(A*(n+1)^d):=D1Budget.pay
    (Rate.gain_one K (input a).g.s (input a).g.delta) (Nat.succ_pos _)
    (show (t:ℝ)≤(R:ℝ)*(G*L+1:ℕ)*Rate.gain K (input a).g.s (input a).g.delta from time)
    (by omega)
  exact ⟨t,natural,space_mono ret (by change R+4096*L≤A*(n+1)^d;omega)⟩

end Paper7.NormalBarrier.EntryCost
#print axioms Paper7.NormalBarrier.EntryCost.ordinary
