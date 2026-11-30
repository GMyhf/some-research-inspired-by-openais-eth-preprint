import Paper7.NativeBarrierAddressScan

/-! The scanner reads precisely the labels and compact exponents of
the original completed-register host, with its actual packet order. -/
noncomputable section
namespace Paper7.NativeBarrierAddress
open NativePhysicalSlots NativePhysicalSlots.File ModeLabels SelectedRows NativeBarrierSeats
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter
attribute [local instance] Classical.propDecidable

def originalLabels (k b:ℕ):Pairs (k+1) (pages (k+1) 64 b):=
  fun p v d=>NativeBarrierSeats.symbols d p v

theorem original_file:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,
    PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀k b K,∀(d:Fin (k+1)) (β:Address (NativeBarrierSeats.symbols (b:=b) (r:=64) d) d.val K)
      (H:ℕ) (g:Fin 64),
      (∀p r j,NativePhysicalSlots.exponent (NativeBarrierSeats.symbols d) β p r j<2^H)→
      Fields.bits (F (RawFamily.binarySource (by decide:7≤252)
        (params (k+1) (pages (k+1) 64 b) d.val H K g.val) (payload (originalLabels k b) d β H)))=
        [decide (NativeBarrierHost.incident d β g)]:=by
  obtain ⟨D,o,F,A,e,time,run_⟩:=ordinary
  exact ⟨D,o,F,A,e,time,fun k b K d β H g width=>
    run_ (k+1) (pages (k+1) 64 b) K (originalLabels k b) d β H g width⟩

end Paper7.NativeBarrierAddress
#print axioms Paper7.NativeBarrierAddress.original_file
