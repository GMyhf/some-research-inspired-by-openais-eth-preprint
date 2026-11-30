import Paper7.PrecisionTransportOriginalReciprocal
import Paper7.PrecisionTransportReachedJets
import Paper7.PrecisionTransportReachedReturn
import Paper7.PrecisionTransportCoefficientPrice
import Paper7.PrecisionTransportScalarRows
import Paper7.PrecisionTransportShiftFile
import Paper7.PrecisionTransportFrozenSchedule
import Paper7.PrecisionTransportSharedWidths
import Paper7.PrecisionTransportCreationRate
import Paper7.PrecisionTransportSignedObserved
import Paper7.AlgebraNativePrintedCompression
import Paper7.NativeValueAddressList

/-! Original finite-word transport. The graph-only control prints the
exact guard, public multiplier and local reciprocal. Their real
computation, input movement and output movement are charged on every
occurrence, including repeats across branches of the unrolled tree. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeBinary FinitePrecision
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
abbrev Address:=Query×ℕ
def guard_ (z:Address):=budget z.1.1.1.s.a z.1.1.1.z.u z.1.1.1.s.E
def delta_ (z:Address):=guard_ z+(z.2+1)
def requested (z:Address):ℕ:=WideProbe.width z.1.1 (z.2+1)
theorem requested_positive (z:Address):0<requested z:=by
  change 0<z.1.1.1.frozen.work (z.1.1.1.z.p-1) (z.2+1) z.1.1.2
  exact (Nat.succ_pos _).trans_le (z.1.1.1.frozen.work_nominal ..)
theorem requested_width:Prints clocked (fun z=>tally (requested z)):=by
  let c:=copy clocked
  let at_:=fun z:Address=>(z.1.1,z.2+1)
  have physical:Prints clocked (childSource∘at_):=c.first.first.both c.second.successor
  exact physical.then_ (child_width.reindex at_)
theorem point_reciprocal:Prints clocked (fun z=>let i:=coord_ z.1;let H:=h z.1.1.1.s.E z.1.1.1.z.u
    encode (requested z) (TruncatedProbeMenu.reduce (requested z) (Reciprocal.scalar i.1 H i.2.val))):=by
  let target:=fun z:Address=>(z.1,requested z-1)
  have predecessor:=NativePublicNumbers.sub clocked requested (fun _=>1) requested_width (constant _ (tally 1))
  have rel:Prints clocked (clocked∘target):=(copy clocked).first.both predecessor
  apply (rel.then_ (reciprocal.reindex target)).congr;intro z
  let i:=coord_ z.1;let H:=h z.1.1.1.s.E z.1.1.1.z.u
  exact congrArg (fun w=>encode w (TruncatedProbeMenu.reduce w (Reciprocal.scalar i.1 H i.2.val)))
    (Nat.sub_add_cancel (requested_positive z))
def publicRecord (z:Address):Files.Word:=
  let i:=coord_ z.1;let H:=h z.1.1.1.s.E z.1.1.1.z.u
  Files.pair (tally (guard_ z))
    (Files.pair (encode (delta_ z) (TruncatedProbeMenu.reduce (delta_ z) (scaled i)))
      (encode (requested z) (TruncatedProbeMenu.reduce (requested z) (Reciprocal.scalar i.1 H i.2.val))))
theorem printed:Prints clocked publicRecord:=by
  let c:=copy clocked;let lv:=fun z:Address=>z.1.1.1
  have parent:Prints clocked (PublicSweep.raw∘lv):=c.first.first.first.both c.first.first.second.first
  exact (parent.then_ (guard.reindex lv)).both (guarded_scalar.both point_reciprocal)
theorem paid:
    ∃D:Decider,∃o:Fin D.k,∃C e:ℕ,∃ticks:Address→ℕ,
      (∀q,FileCall.Returns D o (Fields.word (clocked q)) (Fields.word (publicRecord q)) (ticks q)
        (C*((clocked q).length+1)^e)) ∧
      ∀visits:List Address,(visits.map (fun q=>ticks q+(clocked q).length+(publicRecord q).length)).sum≤
        (visits.map (fun q=>2*(C*((clocked q).length+1)^e)+2*(clocked q).length)).sum:=by
  have physical:=printed.computes
  unfold Computes at physical
  obtain ⟨D,o,C,e,runs⟩:=physical
  choose ticks lim ok using runs
  refine ⟨D,o,C,e,ticks,ok,?_⟩;intro vs
  apply CreationAccess.summed _ _ (fun v=>?_) vs
  have size:=returned_length (ok v);have time:=lim v
  omega
end Paper7.NativeRow.PublicFile.Original
#print axioms Paper7.NativeRow.PublicFile.Original.paid
#print axioms Paper7.NativeSigns.printed_transport
#print axioms Paper7.NativeShadow.Run.shared_requests
#print axioms Paper7.NativeRow.CreationAccess.local_exponent
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.same_addresses
#print axioms Paper7.NativeValueOracle.IntegerFiles.Signed.word_same_addresses
#print axioms Paper7.NativePrintedCuts.compression
