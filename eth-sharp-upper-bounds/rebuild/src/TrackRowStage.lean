import TrackSplitAll
import TrackOrdinal

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary Polynomial PermissionCoordinateInput
open NativeDfsControl.Files
open scoped Polynomial BigOperators

structure RowSeed where
  p : Nat
  d : Nat
  y : Nat

def RowSeed.file (s : RowSeed) : W :=
  pair (tally s.p) (pair (tally s.d) (tally s.y))

noncomputable def RowSeed.poly (s : RowSeed) (j : Nat) :=
  TrackGenerator.divided ((MainParity.printed s.d).map (Int.castRingHom (Coeff s.p))) j

def RowSeed.B (s : RowSeed) := 2*s.d
def RowSeed.z (s : RowSeed) : Coeff s.p := s.y
def RowSeed.h (s : RowSeed) := s.z*(s.z-1)
def RowSeed.pow (s : RowSeed) (j : Nat) := s.h^j

theorem split_degree (a : (Coeff p)[X]) :
    (TrackGenerator.split a).natDegree ≤ a.natDegree := by
  unfold TrackGenerator.split TrackGenerator.rotated
  rw [natDegree_divByMonic _ (monic_X_sub_C 1),natDegree_divByMonic _ monic_X]
  omega

theorem divided_degree (a : (Coeff p)[X]) (j : Nat) :
    (TrackGenerator.divided a j).natDegree ≤ a.natDegree := by
  induction j generalizing a with
  | zero => exact le_rfl
  | succ j ih => exact (ih (TrackGenerator.split a)).trans (split_degree a)

theorem RowSeed.cap (s : RowSeed) (j : Nat) :
    (TrackGenerator.rotated (s.poly j)).natDegree ≤ s.B := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [TrackGenerator.rotated_coeff]
  have hp := (divided_degree ((MainParity.printed s.d).map (Int.castRingHom (Coeff s.p))) j).trans natDegree_map_le
  change (s.poly j).natDegree ≤ (MainParity.printed s.d).natDegree at hp
  have h := MainParity.printed_degree s.d
  have ht : 2*s.d < k := hk
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem divided_succ (a : (Coeff p)[X]) (j : Nat) :
    TrackGenerator.divided a (j+1) = TrackGenerator.split (TrackGenerator.divided a j) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => exact ih (TrackGenerator.split a)

noncomputable def RowSeed.state (s : RowSeed) (j : Nat) : SplitAll :=
  ⟨s.p,s.B,s.poly j,s.cap j⟩

theorem SplitAll.data_vector (s : SplitAll) :
    s.asData = words s.p (s.B+2) s.a.coeff := by
  unfold SplitAll.asData words
  rw [show List.range (s.B+2) = 0 :: (List.range (s.B+1)).map Nat.succ from List.range_succ_eq_map,
    List.flatMap_cons,List.flatMap_map]

abbrev Stage := RowSeed × Nat × W

noncomputable def stageFile (t : Stage) : W :=
  pair t.1.file (pair (t.1.state t.2.1).file
    (pair (encode t.1.p t.1.z) (pair (encode t.1.p (t.1.pow t.2.1)) (pair (tally t.2.1) t.2.2))))

noncomputable def inputSlot (s : RowSeed) (j : Nat) : CoeffStep := ⟨s.p,s.d,s.y,j,s.B+1⟩

theorem slotOK (s : RowSeed) (j : Nat) : (inputSlot s j).heightOK :=
  Nat.lt_succ_of_le (s.cap j)

theorem emits_div_digit :
    Prints stageFile (fun t=>encode t.1.p (TrackedTable.rowCoeff t.1.p t.1.d t.1.y t.2.1)) := by
  let q := copy stageFile
  let q' := q.second.first
  have p : Prints stageFile (fun t=>tally t.1.p) := q'.first
  have Q : Prints stageFile (fun t=>tally (t.1.B+1)) := q'.second.first.successor
  have y := q.second.second.first
  have pow := q.second.second.second.first
  have split := (p.both q'.second.second).then_
    (splitAt_ (fun t : Stage=>encode t.1.p ((t.1.poly t.2.1).coeff 0))
      (fun t=>words t.1.p (t.1.B+1) (fun j=>(t.1.poly t.2.1).coeff (j+1)))
      (fun t=>tally t.1.p) (by intro t; simp [tally,encode_length]))
  let req_ := fun t : Stage => (⟨inputSlot t.1 t.2.1,slotOK t.1 t.2.1⟩ : {r : CoeffStep // r.heightOK})
  have req : Prints stageFile (fun t=>(req_ t).val.file) :=
    p.both (split.first.both (y.both (pow.both (Q.both split.second))))
  exact req.then_ (prints_track_coeff_stage.reindex req_)

theorem advances_division :
    Computes stageFile (fun t=>(t.1.state (t.2.1+1)).file) := by
  let s := copy stageFile
  have x := s.second.first.computes.then_ (computes_split_all.reindex
    (fun t : Stage=>t.1.state t.2.1))
  have next : Computes stageFile (fun t=>(t.1.state (t.2.1+1)).asData) := by
    apply x.congr
    intro t
    rw [SplitAll.data_vector]
    have step : t.1.poly (t.2.1+1)=TrackGenerator.split (t.1.poly t.2.1) := divided_succ _ _
    change words t.1.p (t.1.B+2) ((TrackGenerator.split (t.1.poly t.2.1)).coeff) = _
    rw [show (t.1.state (t.2.1+1)).a=t.1.poly (t.2.1+1) from rfl,step]
    rfl
  exact s.second.first.first.computes.both (s.second.first.second.first.computes.both next)

theorem advances_power :
    Prints stageFile (fun t=>encode t.1.p (t.1.pow (t.2.1+1))) := by
  let s := copy stageFile
  let j := fun t : Stage => Job.mk t.1.p t.1.z (t.1.pow t.2.1)
  have req : Prints stageFile (fun t=>(j t).src) :=
    s.second.first.first.both (s.second.second.first.append s.second.second.second.first)
  apply (req.then_ (prints_power_step.reindex j)).congr
  intro t
  apply congrArg (encode t.1.p)
  change t.1.h*t.1.pow t.2.1=t.1.pow (t.2.1+1)
  unfold RowSeed.pow
  rw [pow_succ]
  exact mul_comm _ _

#print axioms RowSeed.cap
#print axioms emits_div_digit
#print axioms advances_division
#print axioms advances_power
end SharpETH.Compact.ActualTrack
