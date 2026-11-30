import TrackSplitSlot
import TrackGather
import TrackSeedTerm
import Paper7.NativeDfsFileSplit

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary Polynomial PermissionCoordinateInput
open NativeDfsControl.Files
open scoped Polynomial

structure SplitAll where
  p : Nat
  B : Nat
  a : (Coeff p)[X]
  cap : (TrackGenerator.rotated a).natDegree ≤ B

def SplitAll.asData (s : SplitAll) : W :=
  encode s.p (s.a.coeff 0) ++ words s.p (s.B+1) (fun j=>s.a.coeff (j+1))
def SplitAll.file (s : SplitAll) : W :=
  pair (tally s.p) (pair (tally s.B) s.asData)
def SplitAll.tailFile (s : SplitAll) : W :=
  pair (tally s.p) (pair (tally s.B) (words s.p (s.B+1) (fun j=>s.a.coeff (j+1))))

theorem prints_divided_tail :
    Prints SplitAll.file SplitAll.tailFile := by
  let r := copy SplitAll.file
  have split := (r.first.both r.second.second).then_ (splitAt_
    (fun s : SplitAll=>encode s.p (s.a.coeff 0)) (fun s=>words s.p (s.B+1) (fun j=>s.a.coeff (j+1)))
    (fun s=>tally s.p) (by intro s; simp [tally,encode_length]))
  exact r.first.both (r.second.first.both split.second)

theorem split_zero (s : SplitAll) (j : Nat) (h : s.B≤j) :
    (TrackGenerator.split s.a).coeff j = 0 := by
  rw [TrackGenerator.bounded_split_coeff _ _ _ s.cap]
  apply Finset.sum_eq_zero
  intro k hk
  have he := Finset.mem_Icc.mp hk
  omega

theorem prints_actual_slot :
    Prints (fun a : SplitAll × Nat => pair a.1.tailFile (tally a.2))
      (fun a=>encode a.1.p ((TrackGenerator.split a.1.a).coeff a.2)) := by
  let src := fun a : SplitAll × Nat=>pair a.1.tailFile (tally a.2)
  let s := copy src
  let p := s.first.first
  let B := s.first.second.first
  let j := s.second
  let L := diff j (diff j B)
  have v_min (a : SplitAll × Nat) : a.2-(a.2-a.1.B)=min a.1.B a.2 := by omega
  have L' : Prints src (fun a=>tally (min a.1.B a.2)) :=
    L.congr (fun a=>by rw [v_min])
  let f := fun a : SplitAll × Nat => SplitSlot.mk a.1.p a.1.a (min a.1.B a.2) a.1.B a.1.cap (Nat.min_le_left _ _)
  have w : Prints src (fun a=>(f a).raw.file) := by
    apply (p.both (L'.successor.both ((diff B L').both s.first.second.second))).congr
    intro a
    change pair (tally a.1.p)
      (pair (tally (min a.1.B a.2+1)) (pair (tally (a.1.B-min a.1.B a.2))
        (words a.1.p (a.1.B+1) (fun j=>a.1.a.coeff (j+1))))) = _
    have h : min a.1.B a.2+1+(a.1.B-min a.1.B a.2)=a.1.B+1 := by omega
    unfold f SplitSlot.raw TailJob.file
    rw [h]
  apply (w.then_ (prints_split_slot.reindex f)).congr
  intro a
  apply congrArg (encode a.1.p)
  change (TrackGenerator.split a.1.a).coeff (min a.1.B a.2) = _
  by_cases h : a.2≤a.1.B
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega),split_zero _ _ le_rfl,split_zero _ _ (by omega)]

/-- One complete divided state is physically produced from another at the same
measured precision and fixed vector capacity. No slot value is supplied. -/
theorem computes_split_all :
    Computes SplitAll.file (fun s=>words s.p (s.B+2) ((TrackGenerator.split s.a).coeff)) := by
  let out := fun (s : SplitAll) j=>encode s.p ((TrackGenerator.split s.a).coeff j)
  have loop := gather SplitAll.tailFile (fun s=>s.B+1) out prints_actual_slot.computes
  let t := copy SplitAll.file
  exact (((t.second.first.successor).both prints_divided_tail).computes.then_ loop)

#print axioms prints_actual_slot
#print axioms computes_split_all
end SharpETH.Compact.ActualTrack
