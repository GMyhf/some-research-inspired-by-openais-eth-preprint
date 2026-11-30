import Paper7.GlobalParityMomentRecovery

/-! GB7 at the actual positive child. The whole nonadaptive query file
and the ordinary binary count decoder are fixed independently of all
oracle replies. In its promised domain the decoder works on the
actual one-bit answers, in the order printed by the first machine. -/
noncomputable section
namespace Paper7.GlobalParityMoment
set_option maxHeartbeats 750000
open NativeDfsControl NativeDfsControl.Files GlobalParityBinaryTower GlobalParityBinaryQuadratic PermissionFixedPhysicalMap
open DefinitionalCNF CNFCloning PermissionExposedDoubleWire QuadraticVerifier.RankReduction.Tape
open GlobalParityOriginalPermissionFile CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
def leastBit (f:Input) (b:Bool):Prop:=∃(n:ℕ) (F:CNF (Fin n)) (sm:∀v,Fintype.card (Fiber F v)≤3)
    (th:∀c∈F,c.length≤3),Fields.bits f=wire (GlobalParityReflectedQuery.request F sm th) ∧
    ∀(pol:ExposureSeats.Units (GlobalParityReflectedQuery.geo F sm th).slot→Bool) (depth p H dt:ℕ),
      decide ((GlobalParityNativeAddress.word (GlobalParityReflectedQuery.G F) (GlobalParityReflectedQuery.geo F sm th) pol depth
        (PermissionExposedRun.precision (GlobalParityReflectedQuery.G F) p H dt-1)).val%2=1)=b
theorem observed {f:Input} (a:F) (h:GlobalParityWholeRequest.Answers f a.val):leastBit f (bit a):=by
  obtain ⟨n,F_,sm,th,printed,equal⟩:=h;refine ⟨n,F_,sm,th,printed,?_⟩;intro pol depth p H dt
  rw [equal pol depth p H dt]
  rcases GlobalParityCoordinates.bit a with eq|eq <;>rw [eq] <;>decide
def replyBit (V:Verifier) (q:Task) (u:Fin q.total):Bool:=
  let r:=selected ⟨q,u⟩;bit (sample V q.x q.n r.j r.a)
theorem reply_file (V:Verifier) (q:Task):List.ofFn (replyBit V q)=transcript (level q.n) (readings V q).values:=by
  rfl
theorem original (V:Verifier):∃file:Probe→Input,
    Computes Task.file (fun q=>NativeDfsBatch.collected (part file q) q.total) ∧
    (∀q:Task,(q.n≤q.m ∧ q.m<2*q.n) ∧ ∀j:Fin (2*q.t-1),∀a:Fin q.m,
      ∃!u:Fin q.total,(selected ⟨q,u⟩).j=j.val ∧ (selected ⟨q,u⟩).a=a) ∧
    (∀(q:Task) (u:Fin q.total),leastBit (file (selected ⟨q,u⟩)) (replyBit V q u)) ∧
    Computes (fun q:Promised V=>Files.pair q.val.file (List.ofFn (replyBit V q.val)))
      (fun q=>NativeJetBinaryPower.binary (mass V q.val)):=by
  obtain ⟨f,oks,allFiles⟩:=printed_all V
  refine ⟨f,allFiles,fun q=>⟨widths q.n q.pos,ordinal q⟩,?_,recovered_count V⟩
  intro q u;exact observed _ (oks (selected ⟨q,u⟩))
#print axioms original
end Paper7.GlobalParityMoment
end
