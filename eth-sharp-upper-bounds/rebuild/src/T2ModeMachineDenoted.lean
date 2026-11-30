import NativeModeDigits
import NativeRawLayout

set_option autoImplicit false
noncomputable section
open scoped Classical
namespace SharpETH.Compact.ModeTraversal
open Paper7 NativeDfsControl.Files
open NativeBucket.Width.Menu (Base Slot Request indices selection sAt)
open NativeBucket.Width.RawMenu (Job modeJob frame)
open NativeIncidenceEnvelope (Query)
open scoped BigOperators

structure DenotedMode where
  q : Query
  buffer : PositiveBuffer

def DenotedMode.base (u : DenotedMode) : Base :=
  ⟨u.q,u.buffer.val.J,u.buffer.property⟩

def DenotedMode.deg (u : DenotedMode) (q : Slot u.base) :=
  lowNum (DegreeSlot.mk u.buffer.val q.1 q.2).digit.bits

def DenotedMode.nativeReq (u : DenotedMode) (q : Slot u.base) : Request :=
  ⟨q.1.val,q.2.val,u.deg q⟩

theorem records_match_mode (u : DenotedMode) :
    allRequests u.buffer=(indices u.base).map u.nativeReq := by
  unfold allRequests perRow indices List.product
  simp only [List.map_flatMap,List.map_map]; rfl

def DenotedMode.incidences (u : DenotedMode) (q : Slot u.base) :=
  (sAt u.base u.deg q).b.Ngh

def DenotedMode.guard (u : DenotedMode) : GuardInput :=
  ⟨u.buffer.val.K,⟨u.base,allRequests u.buffer⟩⟩

def DenotedMode.file (u : DenotedMode) := pair u.q.input u.buffer.val.source

theorem sum_requests (u : DenotedMode) :
    ((allRequests u.buffer).map Request.d).sum=∑ q : Slot u.base,u.deg q := by
  rw [records_match_mode,List.map_map]
  change ((indices u.base).map u.deg).sum = _
  unfold indices List.product
  rw [List.map_flatMap]
  have hf (xs : List (Fin u.base.J)) :
      (xs.flatMap (fun a => ((List.finRange u.base.J).map (Prod.mk a)).map u.deg)).sum =
        (xs.map (fun a => ((List.finRange u.base.J).map (fun b => u.deg (a,b))).sum)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.map_cons,List.sum_append,List.sum_cons]
      rw [ih, List.map_map]
      rfl
  rw [hf]
  simp only [← List.ofFn_eq_map,List.sum_ofFn]
  exact (Fintype.sum_prod_type ..).symm

/-- The guard precisely joins every row-major physical request to its
true block capacity and global truncation K. It does not compare a
supplied binomial table with itself. -/
theorem guard_semantics (u : DenotedMode) :
    ((∀ r∈u.guard.req.requests,¬rejected u.guard.req.a r) ∧
      (u.guard.req.requests.map Request.d).sum≤u.guard.K) ↔
      legal u.incidences u.buffer.val.K u.deg := by
  change ((∀ r∈allRequests u.buffer,¬rejected u.base r) ∧
      ((allRequests u.buffer).map Request.d).sum≤u.buffer.val.K) ↔ _
  rw [sum_requests,records_match_mode]
  unfold legal
  apply and_congr_left'
  constructor
  · intro h q
    have m : u.nativeReq q∈(indices u.base).map u.nativeReq :=
      List.mem_map.mpr ⟨q,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,rfl⟩
    exact Nat.le_of_not_gt (h _ m)
  · intro h r rr
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp rr
    exact Nat.not_lt_of_ge (h q)

theorem renders_guard_input :
    Computes DenotedMode.file (GuardInput.file ∘ DenotedMode.guard) := by
  let p := copy DenotedMode.file
  let rs := p.second.computes.then_ (actual_row_major_requests.reindex DenotedMode.buffer)
  let J := p.second.second.second.first
  exact p.second.first.computes.both ((J.both p.first).computes.both rs)

theorem measured_actual_mode_guard :
    Computes DenotedMode.file (fun u=>[decide (legal u.incidences u.buffer.val.K u.deg)]) := by
  apply (renders_guard_input.then_ (actual_guard.reindex DenotedMode.guard)).congr
  intro u
  simp only [Function.comp_apply]
  simp only [guard_semantics]

def DenotedMode.compactSource (u : DenotedMode) := (modeJob ⟨u.base,u.deg⟩).src

theorem exact_guarded_stream (u : DenotedMode) :
    u.guard.req.src=u.compactSource := by
  unfold DenotedMode.compactSource DenotedMode.guard modeJob
    NativeBucket.Width.RawMenu.Job.src
  simp only [checkPlan,NativeBucket.Width.RawMenu.plan,records_match_mode,List.map_map]
  rfl

theorem renders_actual_mode :
    Computes DenotedMode.file DenotedMode.compactSource := by
  apply (renders_guard_input.second).congr
  intro u
  exact exact_guarded_stream u

/-- This wrapper advertises legality on the exact same carried query
and byte-record stream given to the native compiler. The forthcoming
FileCall dispatch may branch on the leading bit without recreating
any per-mode table or introducing separate witness values. -/
theorem actual_checked_candidate :
    Computes DenotedMode.file
      (fun u=>[decide (legal u.incidences u.buffer.val.K u.deg)]++u.compactSource) :=
  measured_actual_mode_guard.append renders_actual_mode

#print axioms exact_guarded_stream
#print axioms renders_actual_mode
#print axioms actual_checked_candidate
#print axioms records_match_mode
#print axioms sum_requests
#print axioms guard_semantics
#print axioms measured_actual_mode_guard
end SharpETH.Compact.ModeTraversal

