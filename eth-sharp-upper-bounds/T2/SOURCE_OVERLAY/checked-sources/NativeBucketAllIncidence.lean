import NativeBucketJoint

namespace SharpETH.Compact.NativeBucket.Width.Endpoint
open Paper7 NativeDfsControl.Files ReductionLanguages
open SharpUpper.Canonical (serial)
open NativeHighTerm (mask)

def columns (i j : Nat) : List Bool → W
  | [] => []
  | b::bs => (if b then pair (point i j) [] else []) ++ columns i (j+1) bs

private theorem tail_tally (k : Nat) : (tally k).tail = tally (k-1) := by
  cases k with
  | zero => rfl
  | succ k => simp [tally,List.replicate_succ]

private theorem positive_head (k : Nat) (h : 0<k) : (tally k).headD false=true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  simp [tally,List.replicate_succ]

theorem all_columns (i j : Nat) (ms : List Bool) (k : Nat) (h : ms.count true ≤ k) :
    oneRow i j ms (tally k) = (tally (k-ms.count true),columns i j ms) := by
  induction ms generalizing j k with
  | nil => simp [oneRow,columns]
  | cons b bs ih =>
    cases b with
    | false =>
      simp [oneRow,columns,Cell.rest,Cell.encoded]
      exact ih (j+1) k (by simpa using h)
    | true =>
      have p : 0<k := by simp at h;omega
      have hb : bs.count true≤k-1 := by simp at h;omega
      rw [oneRow]
      dsimp [Cell.rest,Cell.encoded]
      rw [tail_tally,positive_head k p,ih (j+1) (k-1) hb]
      have z : k-1-bs.count true=k-(bs.count true+1) := by omega
      rw [z,List.count_cons_self]
      rfl

theorem render_columns (i j n : Nat) (f : Fin n → Bool) :
    columns i j (List.ofFn f) =
      ((List.finRange n).filter f).flatMap (fun v=>pair (point i (j+v.val)) []) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ,columns,List.finRange_succ]
    rw [ih]
    cases h : f 0 <;>
      simp [h,List.filter_map,Function.comp_def,List.flatMap_map,Nat.add_assoc,Nat.add_comm 1]

def totalInc {n : Nat} (cells : List (Finset (Fin n))) := (cells.map Finset.card).sum

theorem all_incidence_rows {n : Nat} (cells : List (Finset (Fin n))) (i : Nat) :
    allRows i cells (tally (totalInc cells)) =
      ([],(NativeBucket.listFrom i cells).flatMap (fun e=>pair (point e.1 e.2.val) [])) := by
  induction cells generalizing i with
  | nil => rfl
  | cons s ss ih =>
    have co : (mask s).count true=s.card := by
      simpa [List.count_eq_countP] using NativeBalancedBlock.mask_card s
    have en : totalInc (s::ss)=s.card+totalInc ss := by rfl
    have qb : (mask s).count true≤totalInc (s::ss) := by omega
    rw [allRows,all_columns i 0 (mask s) (totalInc (s::ss)) qb]
    dsimp only
    rw [co,en,Nat.add_sub_cancel_left,ih]
    simp [mask,render_columns,NativeBucket.listFrom,List.flatMap_map]

def bucketSource (a : NativeBucket.Job) : Rows :=
  ⟨a.q.n,0,a.cells,tally a.Ngh,[]⟩

theorem actual_incidence_tape : Computes NativeBucket.Job.raw
    (fun a=>a.ordered.flatMap (fun e=>pair (point e.1 e.2.val) [])) := by
  let p := copy NativeBucket.Job.out
  let src := (constant NativeBucket.Job.out []).both
    (p.second.both (p.first.both (constant NativeBucket.Job.out [])))
  let run := src.computes.then_ (rows_all.reindex bucketSource)
  apply (NativeBucket.actual_bucket.then_ run |>.then_
    (copy (fun a=>(bucketSource a).finish)).second.computes).congr
  intro a
  change (allRows 0 a.cells (tally (totalInc a.cells))).2 = _
  rw [all_incidence_rows]
  rfl

#print axioms actual_incidence_tape
#print axioms all_incidence_rows
#print axioms render_columns
#print axioms all_columns
end SharpETH.Compact.NativeBucket.Width.Endpoint



