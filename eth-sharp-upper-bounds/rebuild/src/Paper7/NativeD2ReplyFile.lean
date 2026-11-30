import Paper7.NativeD2ReplyInteger
import Paper7.NativePrimeHornerOriginal

namespace Paper7.NativeD2ReplyInteger
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
  NativeD2ReplySource CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def source (B n v:ℕ) (c:ℕ→ℕ→ℕ):Input:=
  RawFamily.binarySource (by decide:3≤252) (parameters B n v) (payload B n v c)

theorem source_length (B n v:ℕ) (c:ℕ→ℕ→ℕ):
    (source B n v c).1=8*(B+n+v+count B*(length B v*n)+1):=by
  change (RawFamily.file (parameters B n v) (payload B n v c)).length*8=_
  simp only [RawFamily.file,RawFamily.header,parameters,List.length_append,List.length_replicate,
    List.length_map,List.length_nil,List.length_singleton,Nat.zero_add,payload_length]
  change (B+n+v+count B*(length B v*n)+1)*8=_
  ring

theorem ordinary:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀B n v:ℕ,∀c:ℕ→ℕ→ℕ,∀z:ℤ,z.natAbs≤2^B→
        (∀q<count B,q.Prime→ q≠2→ ∀j<NativeD2Reply.length v q,c q j<2^n)→
        (∀q<count B,q.Prime→ q≠2→ NativeD2Reply.residue v q (c q)=(z:ZMod q).val)→
        Fields.bits (f (source B n v c))=NativeCRTIntegerFile.file B z:=by
  obtain ⟨D,o,f,A,e,run_,out⟩:=PermissionExposedSliceFile.ordinary routine (by decide)
    resultT (wordT.plus (.constant 1))
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro B n v c z bound small answers
  have first_:=out (parameters B n v) (payload B n v c)
  change Fields.bits (f (source B n v c))=
    view (rows 0 (memory (payload B n v c)) (routine.rows (parameters B n v)))
      (resultT.eval (parameters B n v)) (wordT.eval (parameters B n v)+1) at first_
  rw [word_value] at first_
  exact first_.trans (computed B n v c z bound small answers)

noncomputable def histogram {v M:ℕ} (weights:Fin v→(Fin M→Bool)→ℤ) (q j:ℕ):ℕ:=
  if h:q.Prime then NativePrimeHorner.originalCoefficients q h weights j else 0

theorem histogram_small (weights:Fin v→(Fin M→Bool)→ℤ) (q:ℕ) (prime:q.Prime)
    (j:ℕ) (hj:j<NativeD2Reply.length v q):histogram weights q j<2^(M+1):=by
  rw [histogram,dif_pos prime]
  exact NativePrimeHorner.original_small q prime weights j hj

theorem histogram_value (weights:Fin v→(Fin M→Bool)→ℤ) (q:ℕ) (prime:q.Prime):
    NativeD2Reply.residue v q (histogram weights q)=(NativeIntegerMonomial.contraction weights:ZMod q).val:=by
  have h:histogram weights q=NativePrimeHorner.originalCoefficients q prime weights:=by
    funext j;rw [histogram,dif_pos prime]
  rw [NativeD2Reply.residue,h]
  exact NativePrimeHorner.original_value q prime weights

theorem original_replies:
    ∃D:Decider,∃o:Fin D.k,∃f:Input→Input,∃A e:ℕ,
      PrintsWithin D o f (fun N=>A*(N+1)^e) ∧
      ∀B M v:ℕ,∀weights:Fin v→(Fin M→Bool)→ℤ,
        (NativeIntegerMonomial.contraction weights).natAbs≤2^B→
        Fields.bits (f (source B (M+1) v (histogram weights)))=
          NativeCRTIntegerFile.file B (NativeIntegerMonomial.contraction weights):=by
  obtain ⟨D,o,f,A,e,run_,law⟩:=ordinary
  refine ⟨D,o,f,A,e,run_,?_⟩
  intro B M v weights bound
  exact law B (M+1) v (histogram weights) (NativeIntegerMonomial.contraction weights) bound
    (fun q _ qp _ j hj=>histogram_small weights q qp j hj)
    (fun q _ qp _=>histogram_value weights q qp)

end Paper7.NativeD2ReplyInteger
#print axioms Paper7.NativeD2ReplyInteger.original_replies
