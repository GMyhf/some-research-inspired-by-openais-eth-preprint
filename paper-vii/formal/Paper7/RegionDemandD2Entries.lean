import Paper7.RegionDemandFrameEmit
import Paper7.NativeDfsLeafContraction
import Paper7.NativeDfsLeafEmptyProduct
import Paper7.NativeDfsArchiveDispatch
import Paper7.NativeDfsVertexCharge
/-! D1 direct leaf initialization, empty-product test, real vertex origin
lookup, and original-root word conversion on the shared regional stack. -/
noncomputable section
namespace Paper7.RegionHierarchy.Deployment.Demand.D2Frames
open NativeDfsControl NativeDfsControl.Files NativeDfsControl.StackFile NativeDfsControl.Routines
open NativeDfsLeaf NativeDfsLeaf.RingFiles NativeDfsLeaf.OwnerFile NativeDfsLeaf.LocalCall
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Frames

def prodEvent (next:ℕ) (j:Product.Job):Event:=if j.N=0 then .complete (block j.s j.w j.ell j.initial) else .advance (enter next (false::j.start))
theorem prod_entry (next:ℕ):Nonempty (Emitter Product.Job.start (prodEvent next)):=by
  let src:=Product.Job.start;let rd:=copy src
  have out:=rd.second.second.second.tag true
  have more:=((enter_file next (rd.tag false)).tag false).tag false
  have count:Prints src (fun j=>tally j.N):=rd.second.second.first
  apply emit;apply Prints.computes
  apply (count.ifEmpty out more).congr;intro j
  simp only [prodEvent,tally,List.length_replicate];split <;>rfl

theorem leaf_entry (next:ℕ):Nonempty (Emitter Bare.Problem.source (fun a=>
    Event.advance (enter next (false::MaskSum.state a.context_ a.s a.w a.ell a.N (MaskFile.mask a.E 0) 0)))):=
  emit ((((enter_file next (Bare.initialized.tag false)).tag false).tag false).computes)

theorem ordinal (next:ℕ):Nonempty (Emitter OwnerFile.Query.source (fun q=>Event.advance (enter next q.word))):=
  emit ((((enter_file next OwnerFile.request).tag false).tag false).computes)

theorem archived (root packet:ℕ):Nonempty (Emitter Lookup.source (fun v=>
    Event.advance (enter (if kind v.site then packet else root) (LocalCall.source v.site)))):=by
  have kind_ :Prints Lookup.source (fun v=>[kind v.site]):=by
    have file:=lookup.congr (fun v=>(LocalCall.direct v.site))
    exact file.then_ (MaskFile.takeBit (fun v:Lookup=>kind v.site) _)
  let left:=((enter_file root lookup).tag false).tag false
  let right:=((enter_file packet lookup).tag false).tag false
  apply emit;apply Prints.computes
  apply (MaskFile.choose kind_ right left).congr;intro v;cases k:kind v.site <;>rfl

theorem root_word (child self:ℕ):Nonempty (CallSite (fun a:RootEntry=>a.metadata.file false)
    (fun a=>a.metadata.request) RootEntry.answer (fun a=>Event.complete a.result) child self):=by
  obtain ⟨R,r,F,C,e,clock,law⟩:=RootWord.ordinary
  have after_:Prints (fun a:RootEntry=>pair a.answer (a.metadata.file false)) RootEntry.result:=
    (convertInput false RootEntry.metadata RootEntry.answer).raw clock
      (fun a:RootEntry=>law a.f a.monic a.n a.deg a.p a.w a.ell a.coefficients a.fits)
  exact Frames.split _ _ _ _ _ _ (((prepared false).reindex RootEntry.metadata).computes) (after_.tag true).computes

end Paper7.RegionHierarchy.Deployment.Demand.D2Frames
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.leaf_entry
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.archived
#print axioms Paper7.RegionHierarchy.Deployment.Demand.D2Frames.root_word
