import Paper7.AlgebraBridgeOrdinaryCoreEvaluation

/-! Complete ordinary polynomial-time one-query preprocessing from the
original graph endpoint file. The same finite frame routine and physical
stack controller are fixed for every graph. Every request graph is
constructed before any oracle invocation, with all storage charged. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem frameCap_mono {m n:ℕ} (h:m≤n):frameCap m≤frameCap n:=
  Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)

theorem stack_run:Computes fresh (fun p=>word p.total (plan p)):=by
  obtain ⟨D,o,A,a,step⟩:=frame_file
  obtain ⟨Z,z,B,b,run_⟩:=StackFile.ordinary D o
  let span:=fun n:ℕ=>(n+1)*(2*frameCap n+2)
  let time:=fun n:ℕ=>A*(frameCap n+1)^a
  let shell:=fun n:ℕ=>B*(span n+1)^b
  have identity_:PolyBound (fun n:ℕ=>n):=PolyBound.identity
  have const_ (k:ℕ):PolyBound (fun _:ℕ=>k):=PolyBound.constant k
  have succ_:PolyBound (fun n:ℕ=>n+1):=PolyBound.add identity_ (const_ 1)
  have cap:PolyBound frameCap:=PolyBound.mul (const_ 1000) (PolyBound.pow succ_ 2)
  have spanPoly:PolyBound span:=PolyBound.mul succ_ (PolyBound.add (PolyBound.mul (const_ 2) cap) (const_ 2))
  have timePoly:PolyBound time:=PolyBound.mul (const_ A) (PolyBound.pow (PolyBound.add cap (const_ 1)) a)
  have shellPoly:PolyBound shell:=PolyBound.mul (const_ B) (PolyBound.pow (PolyBound.add spanPoly (const_ 1)) b)
  have poly:PolyBound (fun n=>(4*n+1)*(shell n+28*time n)+shell n+16*time n):=
    PolyBound.add (PolyBound.add (PolyBound.mul (PolyBound.add (PolyBound.mul (const_ 4) identity_) (const_ 1))
      (PolyBound.add shellPoly (PolyBound.mul (const_ 28) timePoly))) shellPoly)
      (PolyBound.mul (const_ 16) timePoly)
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
  have finalSize:(word p.total (plan p)).length≤span n:=by
    have h:=word_size p.total (plan p) ((plan_arity p).trans p.bounded)
    have h':(word p.total (plan p)).length≤frameCap p.total:=by
      unfold frameCap
      omega
    exact (h'.trans small).trans extent
  have bound:(evaluation p).width≤frameCap n:=(evaluation_width (evaluation p)).trans small
  have depth:(evaluation p).depth≤n:=(evaluation_bounds p).2.1.trans (p.bounded.trans original)
  have occupied:((evaluation p).depth+1)*(2*frameCap n+2)≤span n:=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ depth)
  have calls:(evaluation p).calls+1≤4*n+1:=by
    have h:=(evaluation_bounds p).1
    have dim:=p.bounded.trans original
    omega
  obtain ⟨t,ht,done_⟩:=run_ (evaluation p) (span n) (time n) (time n) finalSize
    (fun r hr=>by
      have h:=(evaluation p).physical_extent (frameCap n) bound r hr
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

theorem original:Computes Endpoint.raw (fun p=>word p.total (plan p)):=
  ((copy Endpoint.raw).tag false).computes.then_ stack_run

theorem factor_fits (p:Endpoint):(plan p).factor<2^width p.total:=
  factorial_fits p.bounded (plan_factor p)

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.stack_run
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.original
