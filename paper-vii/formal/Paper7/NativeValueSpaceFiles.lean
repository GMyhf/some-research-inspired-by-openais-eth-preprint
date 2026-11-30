import Paper7.NativeValueSpaceBitMachine
import Paper7.NormalBarrierTracePhysicalClock

/-! Reusable polynomial-work-space ordinary output files. The same
machine must halt with the complete returned tape. A word written beyond
both the supplied input and every visited head position would still be
blank, which bounds the lengths used in sequential calls. -/
noncomputable section
namespace Paper7.NativeValueOracle.SpaceFile
open NativeDfsControl NativeDfsControl.Files WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages QuadraticVerifier.RankReduction.Physical.Walsh.Replay
open NormalBarrier
set_option maxHeartbeats 800000
attribute [local irreducible] Prints Computes
variable {α:Type}

def Runs (s v:α→Files.Word):Prop:=∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀a,∃t:ℕ,
  FileCall.Returns D o (Fields.word (s a)) (Fields.word (v a)) t (A*((s a).length+1)^e)

theorem from_trace {s v:α→Files.Word} {f:α→ℕ} (h:TraceClock.Runs s v f):Runs s v:=by
  obtain ⟨D,o,A,e,run_⟩:=h;refine ⟨D,o,A,e,fun a=>?_⟩
  obtain ⟨t,_,ret⟩:=run_ a;exact ⟨t,ret⟩
theorem ordinary {s v:α→Files.Word} (h:Prints s v):Runs s v:=from_trace (TraceClock.ordinary h)
theorem reindex {β:Type} {s v:α→Files.Word} (h:Runs s v) (g:β→α):Runs (s∘g) (v∘g):=by
  obtain ⟨D,o,A,e,run_⟩:=h;exact ⟨D,o,A,e,fun a=>run_ (g a)⟩
theorem congr {s u v:α→Files.Word} (h:Runs s u) (eq:∀a,u a=v a):Runs s v:=(funext eq) ▸ h

theorem trace {s v:α→Files.Word} (h:Runs s v):∃f:α→ℕ,(∀a,0<f a) ∧ TraceClock.Runs s v f:=by
  obtain ⟨D,o,A,e,run_⟩:=h;choose t hit using run_
  refine ⟨fun a=>t a+1,fun _=>Nat.zero_lt_succ _,D,o,A+1,e,fun a=>?_⟩
  have pos:0<((s a).length+1)^e:=pow_pos (Nat.zero_lt_succ _) _
  have lower:0<(A+1)*((s a).length+1)^e:=Nat.mul_pos (Nat.zero_lt_succ _) pos
  refine ⟨t a,(Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ lower),space_mono (hit a) ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem physical_length (D:Decider) (o:Fin D.k) (s v:Files.Word) (t W:ℕ)
    (hit:FileCall.Returns D o (Fields.word s) (Fields.word v) t W):
    v.length≤s.length+D.k*(2*W+1)+1:=by
  let R:=D.k*(2*W+1);let j:=s.length+R+1
  by_contra! longer
  have inside:j<v.length:=longer
  have outside:s.length≤j:=by dsimp [j];omega
  have head:=BoundedSpace.scanned_cells D (Fields.word s) t W hit.2.2.2
  have kept:=BoundedSpace.untouched head t le_rfl o (j:ℤ) (Or.inr (by change (R:ℤ)<(j:ℤ);dsimp [j];omega)) 1
  have start:RawWriter.sourceCell (Fields.word s) (j:ℤ) 1=false:=by
    simp [RawWriter.sourceCell,show ¬j<(Fields.word s).1 from Nat.not_lt.mpr outside]
  have finish:RawWriter.sourceCell (Fields.word v) (j:ℤ) 1=true:=by
    simp [RawWriter.sourceCell,show j<(Fields.word v).1 from inside]
  have old: (D.initial (Fields.word s)).tape o (j:ℤ) 1=false:=by
    rw [CircuitRace.ordinary_initial_tape,start];split <;>rfl
  have cur:=hit.2.2.1 (j:ℤ) 1
  change (BoundedSpace.at_ D (Fields.word s) t).tape o _ _=_ at cur
  rw [kept,old,finish] at cur;contradiction

theorem size {s v:α→Files.Word} (h:Runs s v):∃C e:ℕ,∀a,(v a).length≤C*((s a).length+1)^e:=by
  obtain ⟨D,o,A,e,run_⟩:=h
  have poly:PolyBound (fun n=>n+D.k*(2*(A*(n+1)^e)+1)+1):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,d,bill⟩:=poly;refine ⟨C,d,fun a=>?_⟩;obtain ⟨t,hit⟩:=run_ a
  exact (physical_length D o (s a) (v a) t _ hit).trans (bill (s a).length)

theorem then_ {s mid v:α→Files.Word} (first:Runs s mid) (second:Runs mid v):Runs s v:=by
  obtain ⟨H,h,small⟩:=size first
  obtain ⟨D,o,C,e,go⟩:=first;obtain ⟨V,r,J,k,post⟩:=second
  have poly:PolyBound (fun n=>C*(n+1)^e+J*(H*(n+1)^h+1)^k):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨B,d,bill⟩:=poly;refine ⟨call D o V,Preparation.slot o r,B,d,fun a=>?_⟩
  obtain ⟨t,x⟩:=go a;obtain ⟨u,y⟩:=post a
  obtain ⟨n,_,ok⟩:=FileCall.executed D o V r _ _ _ t u _ _ x y
  have lim:=Nat.mul_le_mul_left J (Nat.pow_le_pow_left (Nat.succ_le_succ (small a)) k)
  exact ⟨n,space_mono ok ((max_le (Nat.le_add_right ..) (lim.trans (Nat.le_add_left ..))).trans (bill _))⟩

theorem around {s ask ans out:α→Files.Word} (init:Prints s ask) (work:Runs ask ans)
    (post:Prints (fun a=>Files.pair (ans a) (s a)) out):Runs s out:=by
  obtain ⟨f,pos,body⟩:=trace work
  obtain ⟨H,h,bound⟩:=size (then_ (ordinary init) work)
  exact from_trace (TraceClock.around pos init body post H h bound)

theorem retained {s v:α→Files.Word} (h:Runs s v):Runs s (fun a=>Files.pair (v a) (s a)):=
  around (copy s) h (copy _)

theorem both {s u v:α→Files.Word} (left:Runs s u) (right:Runs s v):Runs s (fun a=>Files.pair (u a) (v a)):=by
  let mid:=fun a=>Files.pair (v a) (s a)
  have combined:=then_ (retained right) (around (copy mid).second left (copy _))
  exact then_ combined (ordinary ((copy _).first.both (copy _).second.first))
end Paper7.NativeValueOracle.SpaceFile
#print axioms Paper7.NativeValueOracle.SpaceFile.physical_length
#print axioms Paper7.NativeValueOracle.SpaceFile.then_
#print axioms Paper7.NativeValueOracle.SpaceFile.around
