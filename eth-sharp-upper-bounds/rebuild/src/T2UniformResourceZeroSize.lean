import T2UniformResourceZeroMode

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace SharpETH.HighLaunch
open Paper7.NativeDfsControl.Files
open SharpETH.Compact
open NativeIncidenceEnvelope (rowFrames)

private theorem frame_step {n : Nat} (r : List (Finset (Fin n)))
    (rows : List (List (Finset (Fin n)))) :
    (rowFrames (r::rows)).length=2*(NativeSupportNormalize.records r).length+1+
      (rowFrames rows).length := by
  simp [rowFrames, SharpUpper.Canonical.serial, SharpUpper.Canonical.pair_length,
    Nat.add_assoc]

theorem raw_rows_fit_file (x : BareParityInput) :
    x.q.rows.length ≤ (rowFrames x.q.rows).length := by
  generalize x.q.rows = rows
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [frame_step,List.length_cons]
    omega

private theorem zero_singleton_record :
    (NativeSupportNormalize.records ([∅] : List (Finset (Fin 0)))).length = 1 := by
  rw [NativeSupportNormalize.records_cons]
  simp [NativeSupportNormalize.records,SharpUpper.Canonical.serial,
    exact_pair_length,NativeHighTerm.mask]

theorem zero_mode_body_size (a : ZeroMode) :
    (rowFrames a.rows).length=3*a.rows.length := by
  rcases a with ⟨p,rows,h⟩
  change (rowFrames rows).length=3*rows.length
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [frame_step,h r (by simp),zero_singleton_record,List.length_cons,ih]
    · omega
    · intro x hx
      exact h x (List.mem_cons_of_mem _ hx)

theorem zero_mode_request_size (a : ZeroMode) :
    a.src.length=2*a.retained+2+3*a.rows.length := by
  unfold ZeroMode.src NativeIncidenceEnvelope.Query.input
  rw [exact_pair_length,exact_pair_length]
  simp [ZeroMode.query,tally,zero_mode_body_size]
  omega

/-- A residual zero-width call produced by the all-high fallback has word
size at most three times the original actual file size plus its terminator.
This uses both the genuine framed bytes and the normalized singleton rows. -/
theorem zero_rest_linear (x : BareParityInput) (a : ZeroMode)
    (n : a.retained=x.q.n) (m : a.rows.length≤x.q.rows.length) :
    a.src.length+1≤3*(x.file.length+1) := by
  rw [zero_mode_request_size,n]
  have f := raw_rows_fit_file x
  simp [BareParityInput.file,NativeIncidenceEnvelope.Query.input,
    exact_pair_length,tally]
  omega

#print axioms raw_rows_fit_file
#print axioms zero_mode_body_size
#print axioms zero_mode_request_size
#print axioms zero_rest_linear
end SharpETH.HighLaunch

