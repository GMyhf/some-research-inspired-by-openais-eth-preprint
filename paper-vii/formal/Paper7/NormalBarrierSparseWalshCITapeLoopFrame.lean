import Paper7.NormalBarrierSparseWalshCITapeByteFold
import Paper7.NormalBarrierSparseWalshCITapeFinitePass
import Paper7.NativeDfsMeasuredIteration

/-! Linear physical encoders at the boundaries of the existing loop
controller. Both operate on long words and have a linear true clock. -/
namespace Paper7.NormalBarrier.SparseWalshCI.LoopFrame
open WordSimulation.MultiTape NativeDfsControl NativeDfsControl.Files NativeDfsControl.Exchange
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def wrap:TapeFold.Spec Unit Bool:=⟨fun _=>[],fun x=>[x],fun _=>[true,false],fun _ _=>(),fun _ b=>[true,b],fun _=>[false]⟩
theorem local_:TapeFold.Ordinary wrap := by
  let s:=TapeFold.pair wrap
  have bit:Computes s (fun a=>[a.2]):=(Files.copy s).computes.second
  exact ⟨(constant _ [true,false]).computes,(constant s []).computes,(constant s [true]).computes.append bit,(constant _ [false]).computes⟩
theorem bytes (x:Word):TapeFold.process wrap () x=((),Scratch.Map.pairs x) := by
  induction x with
  | nil=>rfl
  | cons b bs ih=>change ((TapeFold.process wrap () bs).1,[true,b]++(TapeFold.process wrap () bs).2)=_
                  rw [ih];rfl
theorem small (x:Word):TapeFold.sizes wrap 2 () x:=by
  induction x with | nil=>exact Nat.zero_le _ | cons b bs ih=>exact ⟨by decide,show 1≤2 from by decide,le_rfl,ih⟩
theorem wrapRun:∃D:Decider,∃o:Fin D.k,∃A:ℕ,∀x:Word,∃u≤(x.length+1)*A,
    FileCall.Returns D o (Fields.word x) (Fields.word (Encoding.source false x)) u u := by
  obtain ⟨D,o,K,k,run⟩:=ByteFold.physical wrap () (fun _=>rfl) local_
  refine ⟨D,o,4*(K*3^k),?_⟩;intro x
  obtain ⟨u,cu,h⟩:=run 2 x (small x) (by decide) (by exact Nat.le_succ 1)
  have out:TapeFold.result wrap () x=Encoding.source false x:=by unfold TapeFold.result;rw [bytes];rfl
  rw [out] at cu h;rw [Encoding.length_] at cu
  refine ⟨u,cu.trans ?_,h⟩
  calc
    _≤((x.length+1)*4)*(K*3^k):=Nat.mul_le_mul_right (K*3^k) (by omega)
    _=_:=Nat.mul_assoc ..

inductive Mode where | first | next | mark | value deriving DecidableEq,Fintype
def name:Mode→Word | .first=>[] | .next=>[false] | .mark=>[true] | .value=>[true,true]
def strip:FinitePass.Spec Mode:=⟨.first,name,rfl,fun
  | .first,_=>(.next,none) | .next,_=>(.mark,none) | .mark,b=>(if b then .value else .mark,none)
  | .value,b=>(.mark,some b),fun _=>none⟩
theorem stripped (x:Word):FinitePass.scan strip .mark (Scratch.Map.pairs x++[false])=(.mark,x):=by
  induction x with
  | nil=>rfl
  | cons b bs ih=>
    change ((FinitePass.scan strip .mark (Scratch.Map.pairs bs++[false])).1,b::(FinitePass.scan strip .mark (Scratch.Map.pairs bs++[false])).2)=_
    rw [ih]
theorem trimRun:∃D:Decider,∃o:Fin D.k,∃A:ℕ,∀x:Word,∃u≤((Encoding.source true x).length+1)*A,
    FileCall.Returns D o (Fields.word (Encoding.source true x)) (Fields.word x) u u := by
  have inj:Function.Injective strip.code:=by intro a b h;cases a <;>cases b <;>simp_all [strip,name]
  obtain ⟨D,o,A,run⟩:=FinitePass.physical strip inj
  refine ⟨D,o,A,?_⟩;intro x
  have h:=run (Encoding.source true x)
  have out:FinitePass.result strip (Encoding.source true x)=x:=by
    change (FinitePass.scan strip .mark (Scratch.Map.pairs x++[false])).2++[]=x
    rw [stripped,List.append_nil]
  rw [out] at h;exact h
end Paper7.NormalBarrier.SparseWalshCI.LoopFrame
#print axioms Paper7.NormalBarrier.SparseWalshCI.LoopFrame.wrapRun
#print axioms Paper7.NormalBarrier.SparseWalshCI.LoopFrame.trimRun

