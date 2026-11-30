import HighParityEntry

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl.Files Paper7.ReductionLanguages
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation
open SharpETH.Compact
open NativeIncidenceEnvelope (rowFrames)

private theorem normalized_nonempty_singleton {α : Type} [DecidableEq α] [IsEmpty α]
    (r : List (Finset α)) (nz : r ≠ []) (d : r.Nodup) :
    r = [∅] := by
  have empty (s : Finset α) : s=∅ := by
    ext i
    exact isEmptyElim i
  cases r with
  | nil => exact False.elim (nz rfl)
  | cons s tail =>
    cases tail with
    | nil => rw [empty s]
    | cons t rest =>
      have no := (List.nodup_cons.mp d).1
      exact False.elim (no (by simp [empty s,empty t]))

theorem all_high_zero_width (q : Query) (h : q.H → Bool) (all : q.H=Finset.univ) :
    (q.modeQuery h).n=0 := by
  change (NativePhysicalSlots.slots (LiveDomain.free (q.high h))).length=0
  rw [high_eq q h, all]
  simp [NativePhysicalSlots.slots,LiveDomain.free]

theorem all_high_nonempty_singleton (q : Query) (h : q.H → Bool) (all : q.H=Finset.univ)
    (r : List (Finset (q.live h))) (hr : r∈q.liveRows h) : r=[∅] := by
  haveI : IsEmpty (q.live h) := ⟨fun i=>Fin.elim0 (all_high_zero_width q h all ▸ i)⟩
  have neat := (List.mem_filter.mp hr)
  obtain ⟨old,_,e⟩ := List.mem_map.mp neat.1
  apply normalized_nonempty_singleton r
  · intro z
    simp [z] at neat
  · rw [←e]
    exact LiveDomain.live_distinct (q.job h old)

structure ZeroMode where
  retained : Nat
  rows : List (List (Finset (Fin 0)))
  normalized : ∀ r∈rows,r=[∅]

def ZeroMode.query (a : ZeroMode) : NativeIncidenceEnvelope.Query := ⟨0,a.rows⟩
def ZeroMode.src (a : ZeroMode) := pair (tally a.retained) a.query.input
def ZeroMode.answer (a : ZeroMode) := lowBits (a.retained+1) (NativeSourceCount.sourceCount a.query)

theorem zero_mode_exact (a : ZeroMode) :
    NativeSourceCount.sourceCount a.query = if a.rows.isEmpty then 1 else 0 := by
  classical
  rcases a with ⟨p,rows,norm⟩
  cases rows with
  | nil =>
    simp [NativeSourceCount.sourceCount,ZeroMode.query,countEven]
  | cons r rows =>
    have rz := norm r (by simp)
    change countEven (fun (A : Finset (Fin 0)) (i : Fin (r::rows).length) =>
      (monomialCount ((r::rows).get i) A : Int)) = 0
    unfold countEven
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro A mem
    simp only [Finset.mem_filter] at mem
    have m := mem.2 ⟨0,by simp⟩
    change (2:Int) ∣ (monomialCount r A : Int) at m
    rw [rz] at m
    norm_num [monomialCount] at m

private theorem zero_bits (n : Nat) : lowBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lowBits,ih,List.replicate_succ]

theorem zero_residual_reader : Computes ZeroMode.src ZeroMode.answer := by
  let p := copy ZeroMode.src
  let raw := fun a : ZeroMode=>tally a.retained
  have pad : Prints ZeroMode.src (fun a=>List.replicate a.retained false) := by
    apply (p.first.then_ (substitute raw (fun _=>[false]))).congr
    intro a
    rw [←List.map_eq_flatMap]
    simp [raw,tally]
  have test : Prints ZeroMode.src (fun a=>[a.rows.isEmpty]) := by
    apply (p.second.second.ifEmpty (constant ZeroMode.src [true])
      (constant ZeroMode.src [false])).congr
    intro a
    change (if (rowFrames a.rows).length=0 then [true] else [false])=[a.rows.isEmpty]
    cases h : a.rows with
    | nil => rfl
    | cons r rs =>
      simp [rowFrames,SharpUpper.Canonical.serial, SharpUpper.Canonical.pair_length]
  exact ((test.append pad).congr (fun a=>by
    rw [ZeroMode.answer,zero_mode_exact]
    cases a.rows.isEmpty <;> simp [lowBits,zero_bits])).computes

#print axioms all_high_zero_width
#print axioms all_high_nonempty_singleton
#print axioms zero_mode_exact
#print axioms zero_residual_reader
end SharpETH.HighLaunch

