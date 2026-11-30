import Paper7.NativeBarrierMenuData
import Paper7.NativeJetConstantFile
import Paper7.NativeDfsFileCallback

/-! All actual addressed child contractions share one ordinary
polynomial-file procedure. Every coefficient of zero, one, or the
complete probe is generated and the real mode/label tests select it. -/
noncomputable section
namespace Paper7.NativeBarrierMenu.Request
open NativeBinary NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
attribute [local instance] Classical.propDecidable

theorem constant_coordinates (b:Bool):Prints source (fun a=>a.coordinates (if b then 1 else 0)):=by
  let ns:=fun a:Request=>NativeJetConstantFile.params (a.p+1) a.ell a.n b
  have fields (j:Fin 4):Prints source (fun a=>tally (ns a j)):=by
    fin_cases j
    · exact scalar_field 0
    · exact scalar_field 1
    · exact scalar_field 2
    · exact constant source (tally b.toNat)
  have request:=frame source (by decide:4≤252) ns (fun _=>[]) fields (constant source [])
  obtain ⟨D,o,F,A,e,time,run_⟩:=NativeJetConstantFile.ordinary
  exact request.raw time (fun a=>run_ (a.p+1) a.ell a.n b a.f a.monic a.degree)

theorem unhit:Prints source (fun a=>a.coordinates (if a.distinguished then a.probe else 1)):=by
  have choose:=comparison.ifEmpty original_probe (constant_coordinates true)
  apply choose.congr
  intro a
  have eq:(tally (a.g.val-(a.γ a.d).val+((a.γ a.d).val-a.g.val))).length=0↔a.distinguished:=by
    rw [tally,List.length_replicate]
    constructor
    · intro h
      apply Fin.ext
      omega
    · intro h
      change a.g=a.γ a.d at h
      rw [h]
      simp
  by_cases h:a.distinguished
  · rw [if_pos (eq.mpr h),if_pos h]
  · rw [if_neg (fun t=>h (eq.mp t)),if_neg h]
    rfl

theorem positive_flag:Prints source (fun a=>if a.hit then [true] else []):=by
  have result:=read_hit.then_ (substitute (fun a:Request=>[decide a.hit]) (fun b=>if b then [true] else []))
  apply result.congr
  intro a
  by_cases h:a.hit <;> simp [h]

theorem printed:Prints source output:=by
  have result:=positive_flag.ifEmpty unhit (constant_coordinates false)
  apply result.congr
  intro a
  rw [output,classified]
  by_cases h:a.hit <;> simp [h]

theorem original_file:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀a:Request,
    let P:=A*(a.source.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word a.source) (Fields.word a.output) t P:=by
  obtain ⟨D,o,A,e,run_⟩:=printed.returns
  refine ⟨D,o,A,e,?_⟩
  intro a
  obtain ⟨t,ht,correct⟩:=run_ a
  exact ⟨t,ht,space_mono correct ht⟩

end Paper7.NativeBarrierMenu.Request
#print axioms Paper7.NativeBarrierMenu.Request.original_file
