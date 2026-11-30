import Paper7.NativeBarrierMenuFile
import Paper7.NativeBarrierAddressPositive

/-! The completed product at any original mode address has the same
whole-coordinate ordinary implementation: read the actual address,
then select the complete original probe or the generated zero word. -/
noncomputable section
namespace Paper7.NativeBarrierMenu.Request
open NativeBinary NativeDfsControl NativeDfsControl.Files NativePackets NativeNetwork
open NativePhysicalSlots NativeBarrierAddress
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def positive (a:Request):Prop:=a.β≠ZeroMode.empty (NativeBarrierSeats.symbols a.d) a.d.val a.p
def modeProduct (a:Request):a.Ring:=∏g:Fin 64,
  contraction (SelectedRecurrence.childNet (NativeBarrierSeats.symbols a.d) a.d.isLt a.t a.ζ a.packing_
    (NativeBarrierHost.groups a.γ a.copies a.switch (NativeBarrier.table a.Ring a.h) a.d) a.β g)
def modeOutput (a:Request):List Bool:=a.coordinates a.modeProduct

theorem mode_classified (a:Request):a.modeProduct=if a.positive then 0 else a.probe:=by
  by_cases yes:a.positive
  · rw [if_pos yes]
    obtain ⟨g,hit⟩:=(any_iff (NativeBarrierSeats.symbols a.d) a.β).mpr yes
    apply Finset.prod_eq_zero (Finset.mem_univ g)
    dsimp only [packing_]
    rw [NativeBarrierHost.whole_child_menu a.γ a.copies a.switch (NativeBarrier.table a.Ring a.h) a.d a.t a.ζ
      (algebraMap TruncatedProbeMenu.Base a.Ring) a.nilpotent a.active a.β g]
    exact if_pos hit
  · rw [if_neg yes]
    have empty:a.β=ZeroMode.empty (NativeBarrierSeats.symbols a.d) a.d.val a.p:=not_ne_iff.mp yes
    unfold modeProduct
    rw [empty]
    exact (NativeBarrierHost.actual_zero_product a.γ a.copies a.switch (NativeBarrier.table a.Ring a.h) a.d a.t a.ζ
      (algebraMap TruncatedProbeMenu.Base a.Ring) a.nilpotent a.active).symm

theorem read_positive:Prints source (fun a=>[decide a.positive]):=by
  obtain ⟨D,o,F,C,d,time,run_⟩:=NativeBarrierAddress.positive_file
  apply (copy source).second.first.raw time
  intro a
  have result:=run_ (a.k+1) (NativeBarrierSeats.pages (a.k+1) 64 a.c) a.p
      a.labels a.d a.β a.H a.g.val a.width
  apply result.trans
  congr 1
  exact decide_eq_decide.mpr Iff.rfl

theorem mode_printed:Prints source modeOutput:=by
  have flags:Prints source (fun a=>if a.positive then [true] else []):=by
    have result:=read_positive.then_ (substitute (fun a:Request=>[decide a.positive]) (fun b=>if b then [true] else []))
    apply result.congr
    intro a
    by_cases h:a.positive <;> simp [h]
  have result:=flags.ifEmpty original_probe (constant_coordinates false)
  apply result.congr
  intro a
  rw [modeOutput,mode_classified]
  by_cases h:a.positive <;> simp [h]

theorem mode_file:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀a:Request,
    let P:=A*(a.source.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word a.source) (Fields.word a.modeOutput) t P:=by
  obtain ⟨D,o,A,e,run_⟩:=mode_printed.returns
  refine ⟨D,o,A,e,?_⟩
  intro a
  obtain ⟨t,ht,correct⟩:=run_ a
  exact ⟨t,ht,space_mono correct ht⟩

end Paper7.NativeBarrierMenu.Request
#print axioms Paper7.NativeBarrierMenu.Request.mode_file
