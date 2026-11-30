import Paper7.NormalBarrierSparseWalshCITapeReadoutCount
import Paper7.NormalBarrierSparseWalshCITapeOriginalRate

/-! Original near-linear sparse Walsh theorem on one standard input
file and one actual ordinary multitape run. The tape returns the
original count followed by the duplicate-free exact signed spectrum.
The transition clock and its all-time workspace refer to that same run. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.PhysicalTape
open QuadraticVerifier QuotientRecovery TraceSlices TapeSeed PhysicalRounds
open NativeDfsControl NativeDfsControl.Files CircuitEncoding CircuitLanguages CircuitLanguages.Preparation
open scoped Classical
set_option maxRecDepth 9000
set_option maxHeartbeats 1100000
def source (c:Circuit (Fin w)) (s:ℕ):=Files.pair (ExplicitFile.word c) (Code.field (Fields.width s) s)
def output (w:ℕ) (count:ℕ) (pairs:List (X w×ℤ)):=Files.pair (signed w count) (Scratch.Map.records (pairs.map OutputStreams.rec))
theorem original (α:ℝ) (positive:0<α):∃D:ReductionLanguages.Decider,∃o:Fin D.k,∃K:ℝ,0<K ∧ ∃e:ℕ,
    ∀(w:ℕ) (c:Circuit (Fin w)) (s:ℕ),0<s→(TraceSlices.spectrum (predicate c)).card≤s→
    ∃pairs:List (X w×ℤ),(pairs.map Prod.fst).Nodup ∧ pairs.length≤s ∧
      (∀u z,(u,z)∈pairs↔walsh (predicate c) u≠0 ∧ z=walsh (predicate c) u) ∧
      (∀u z,(u,z)∈pairs→∀tail,parseSigned w (signed w z++tail)=some (z,tail)) ∧
      (∀tail,parseSigned w (signed w (accepted c.eval:ℤ)++tail)=some ((accepted c.eval:ℤ),tail)) ∧
      ∃T:ℕ,(T:ℝ)≤K*(s:ℝ)^(1+α)*(Work.sourceSize w c.gates:ℝ)^e ∧
        FileCall.Returns D o (Fields.word (source c s)) (Fields.word (output w (accepted c.eval) pairs)) T T := by
  obtain ⟨t,tp,clock⟩:=TapeSeed.original_clock α positive
  obtain ⟨D,o,A,a,compute⟩:=ReadoutCount.machine t tp
  obtain ⟨K,pos,e,rate⟩:=clock A a
  refine ⟨D,o,K,pos,e,?_⟩;intro w c s sp cap
  let p:TapeSeed.Origin:=⟨w,c,s⟩;let i:Problem:=⟨p,sp,cap⟩
  let xs:=RecoveredPairs.pairs i t tp
  have semantic (u:X w) (z:ℤ):(u,z)∈xs↔walsh (predicate c) u≠0 ∧ z=walsh (predicate c) u:=RecoveredPairs.member_ i t tp u z
  obtain ⟨T,hT,run⟩:=compute i
  refine ⟨xs,RecoveredPairs.nodup i t tp,RecoveredPairs.short i t tp,semantic,?_,?_,T,?_,run⟩
  · intro u z hit tail;rw [(semantic u z).1 hit |>.2];exact signed_roundtrip _ _ (walsh_bound ..) _
  · intro tail;apply signed_roundtrip
    have z:walsh (predicate c) 0=(accepted c.eval:ℤ):=by rw [SparseWalshCI.zero,accepting]
    rw [←z];exact walsh_bound ..
  · exact (show (T:ℝ)≤(2^(p.B t)*(A*(p.source.length+1)^a):ℕ) by exact_mod_cast hT).trans (rate p sp)
end Paper7.NormalBarrier.SparseWalshCI.PhysicalTape
#print axioms Paper7.NormalBarrier.SparseWalshCI.PhysicalTape.original
