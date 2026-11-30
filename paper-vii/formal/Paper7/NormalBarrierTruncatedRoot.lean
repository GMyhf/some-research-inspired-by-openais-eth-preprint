import Paper7.NormalBarrierTruncatedOriginal
import Paper7.NormalBarrierD1Budget

/-! The true private-entry evaluator is inserted into the original
variable-jet D1 machine. The exponent uses the unchanged original
scale and degree, while all jet/entry files enter the polynomial factor. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.TruncatedDirectory
open NativeDfsControl NativeDfsControl.Files NativeDfsActive
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

structure Ready (C c : ℕ) where
  input : Source
  hidden : ℕ
  privateBound : ∀i,(input.programs i).hidden≤hidden
  root : History.RootBounds input.g C
  cap : input.g.p≤c*(input.g.s+1)
def Ready.source (a : Ready C c) := a.input.g.source
def Ready.answer (a : Ready C c) := a.input.problem.answer
def Ready.gas (K : ℕ) (a : Ready C c) :=
  (2^a.hidden+1)*⌈Rate.gain K a.input.g.s a.input.g.delta⌉₊

theorem ordinary (C c : ℕ) : ∃K : ℕ,DensePacketRing.Timed
    (Ready.source (C:=C) (c:=c)) Ready.answer (Ready.gas K) := by
  obtain ⟨D,o,B,b,entry⟩:=callback
  obtain ⟨Z,z,J,j,K,run_⟩:=History.timed D o C c
  let local_:=fun n:ℕ=>B*(100*(n+1))^b
  let root_:=fun n:ℕ=>J*(n+1)^j
  have pl:PolyBound local_:=(PolyBound.constant B).mul
    (((PolyBound.constant 100).mul (PolyBound.identity.add (PolyBound.constant 1))).pow b)
  have pr:PolyBound root_:=⟨J,j,fun _=>le_rfl⟩
  have poly:PolyBound (fun n=>root_ n*(local_ n+1)+root_ n+4096*local_ n):=
    ((pr.mul (pl.add (PolyBound.constant 1))).add pr).add ((PolyBound.constant 4096).mul pl)
  obtain ⟨A,d,pay⟩:=poly
  refine ⟨K,Z,z,A,d,?_⟩
  intro a
  let n:=a.source.length
  let L:=local_ n
  let R:=root_ n
  let G:=2^a.hidden+1
  let q:=⌈Rate.gain K a.input.g.s a.input.g.delta⌉₊
  have valid:=entry a.input a.hidden a.privateBound
  obtain ⟨t,time,ret⟩:=run_ a.input.problem (G*L) L a.root a.cap valid
  have bound:R*(L+1)+R+4096*L≤A*(n+1)^d:=pay n
  have natural:t≤(G*q)*(A*(n+1)^d):=D1Budget.pay
    (Rate.gain_one K a.input.g.s a.input.g.delta) (Nat.succ_pos _)
    (show (t:ℝ)≤(R:ℝ)*(G*L+1:ℕ)*Rate.gain K a.input.g.s a.input.g.delta from time)
    (by omega)
  exact ⟨t,natural,space_mono ret (by change R+4096*L≤A*(n+1)^d;omega)⟩

end Paper7.NormalBarrier.TruncatedDirectory
#print axioms Paper7.NormalBarrier.TruncatedDirectory.ordinary
