import Paper7.AlgebraBridgeOrdinaryEvaluation

/-! Complete ordinary polynomial-time execution from the original
graph endpoint file. The same finite frame routine and physical stack
controller are fixed for every graph; no trace, stack or answers are
part of the input. Every occupied file, clock and stack depth is charged. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem frameCap_mono {m n:ℕ} (h:m≤n):frameCap m≤frameCap n:=
  Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

theorem stack_run:Computes fresh (fun p=>reply (width p.total) p.answer):=by
  obtain ⟨D,o,A,a,step⟩:=frame_file
  obtain ⟨Z,z,B,b,run_⟩:=StackFile.ordinary D o
  let span:=fun n:ℕ=>(n+1)*(2*frameCap n+2)
  let time:=fun n:ℕ=>A*(frameCap n+1)^a
  let shell:=fun n:ℕ=>B*(span n+1)^b
  have poly:PolyBound (fun n=>(4*n+1)*(shell n+28*time n)+shell n+16*time n):=by
    dsimp only [span,time,shell,frameCap]
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨C,c,pay⟩:=poly
  refine ⟨Z,z,C,c,?_⟩
  intro p
  let n:=(fresh p).length
  have original:p.total≤n:=by
    have h:=p.total_le_raw
    change p.total≤(false::p.raw).length
    rw [List.length_cons]
    omega
  have small:frameCap p.total≤frameCap n:=frameCap_mono original
  have extent:frameCap n≤span n:=by
    have h:2*frameCap n+2≤span n:=Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ n)
    omega
  have finalSize:(reply (width p.total) p.answer).length≤span n:=by
    have h:=reply_size p.total p.answer
    have h':(reply (width p.total) p.answer).length≤frameCap p.total:=by
      unfold frameCap
      omega
    exact (h'.trans small).trans extent
  have bound:p.evaluation.width≤frameCap n:=(evaluation_width p.evaluation).trans small
  have depth:p.evaluation.depth≤n:=p.evaluation_bounds.2.1.trans (p.bounded.trans original)
  have occupied:(p.evaluation.depth+1)*(2*frameCap n+2)≤span n:=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ depth)
  have calls:p.evaluation.calls+1≤4*n+1:=by
    have h:=p.evaluation_bounds.1
    have dim:=p.bounded.trans original
    omega
  obtain ⟨t,ht,done_⟩:=run_ p.evaluation (span n) (time n) (time n) finalSize
    (fun r hr=>by
      have h:=p.evaluation.physical_extent (frameCap n) bound r hr
      exact ⟨h.1.trans occupied,h.2.trans occupied⟩)
    (fun r _ allowed=>by
      obtain ⟨f,source,event⟩:=allowed.1
      obtain ⟨u,hu,ret⟩:=step f
      have len:f.raw.length≤frameCap n:=by rw [source];exact allowed.2.1.trans small
      have fee:A*(f.raw.length+1)^a≤time n:=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ len) _)
      dsimp only at ret
      refine ⟨u,hu.trans fee,?_⟩
      simpa only [source,event] using space_mono ret fee)
  have charged:t≤(4*n+1)*(shell n+28*time n):=ht.trans (Nat.mul_le_mul_right _ calls)
  have cost:=pay n
  dsimp only at cost
  refine ⟨t,?_,space_mono done_ ?_⟩
  · change t≤C*(n+1)^c
    omega
  · change shell n+16*time n≤C*(n+1)^c
    omega

theorem Endpoint.original:Computes Endpoint.raw (fun p=>reply (width p.total) p.answer):=
  ((copy Endpoint.raw).tag false).computes.then_ stack_run

theorem Endpoint.structured_file:Computes
    (fun p:{p:Endpoint//p.Structured}=>p.val.raw)
    (fun p=>reply (width p.val.total) (some p.val.count)):=
  (Endpoint.original.reindex Subtype.val).congr (fun p=>congrArg _ (p.val.answer_complete p.property))

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.stack_run
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.original
#print axioms Paper7.PermissionBridgeOrdinary.Endpoint.structured_file
