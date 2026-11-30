import NativeIncidenceQuery

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeIncidenceEnvelope
open Paper7 NativeDfsControl Files
open NativeHighTerm (mask)
open NativeSupportNormalize (records records_cons)
open SharpUpper.Canonical (serial pair_length)

private theorem physical_pair_length (a b : List Bool) :
    (pair a b).length=2*a.length+1+b.length := pair_length a b

theorem actual_records_length {n : Nat} (row : List (Finset (Fin n))) :
    (records row).length=row.length*(2*n+1) := by
  induction row with
  | nil => simp [records,serial]
  | cons S row ih =>
    rw [records_cons,physical_pair_length,ih,List.length_cons]
    have h : (mask S).length=n := by simp [mask]
    rw [h]
    ring

private theorem frames_cons {n : Nat} (x : List (Finset (Fin n))) (xs : List (List (Finset (Fin n)))) :
    rowFrames (x::xs)=pair (records x) (rowFrames xs) := by
  simp [rowFrames,serial,NativeSupportNormalize.pair_cat]

theorem actual_row_frames_bound {n : Nat} (rows : List (List (Finset (Fin n)))) (b : Nat)
    (h : ∀ row∈rows,row.length≤b) :
    (rowFrames rows).length ≤ rows.length*(2*b*(2*n+1)+1) := by
  induction rows with
  | nil => simp [rowFrames,serial]
  | cons row rows ih =>
    have p := ih (fun x m=>h x (List.mem_cons_of_mem _ m))
    have q := Nat.mul_le_mul_right (2*n+1) (h row (List.mem_cons_self ..))
    rw [frames_cons,physical_pair_length,actual_records_length,List.length_cons]
    have r : 2*(row.length*(2*n+1)) ≤ 2*b*(2*n+1) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 q
    simp only [Nat.add_mul,Nat.one_mul]
    omega

/-- Includes the native unary dimension and all nested row framing. -/
theorem actual_query_bytes_bound (q : Query) (L b : Nat)
    (hrows : q.rows.length≤L) (hterms : ∀ row∈q.rows,row.length≤b) :
    q.input.length+1 ≤ 2*q.n+2+L*(2*b*(2*q.n+1)+1) := by
  have a := (actual_row_frames_bound q.rows b hterms).trans (Nat.mul_le_mul_right _ hrows)
  unfold Query.input
  rw [physical_pair_length]
  simp only [tally,List.length_replicate]
  omega

#print axioms actual_records_length
#print axioms actual_row_frames_bound
#print axioms actual_query_bytes_bound
end SharpETH.Compact.NativeIncidenceEnvelope