import TrackRowStage
import TrackSeedFile
import TrackBankLoop

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeBinary PermissionCoordinateInput
open NativeDfsControl.Files
open SharpUpper.Canonical.Loop ReductionLanguages

noncomputable section
def rowPrefix (s : RowSeed) (j : Nat) : W :=
  words s.p j (TrackedTable.rowCoeff s.p s.d s.y)

def rowState (s : RowSeed) (j : Nat) := stageFile (s,j,rowPrefix s j)

theorem rowPrefix_push (s : RowSeed) (j : Nat) :
    rowPrefix s (j+1) =
      rowPrefix s j ++ encode s.p (TrackedTable.rowCoeff s.p s.d s.y j) := by
  simp [rowPrefix,words,List.range_succ,List.flatMap_append]

theorem row_step :
    Computes (fun t : Stage=>false::stageFile t)
      (fun t=>decide (t.1.d-t.2.1=0)::stageFile
        (t.1,t.2.1+1,t.2.2++encode t.1.p (TrackedTable.rowCoeff t.1.p t.1.d t.1.y t.2.1))) := by
  let raw := fun t : Stage=>false::stageFile t
  have base : Prints raw stageFile := dropOne (fun _ : Stage=>false) stageFile
  let base₂ := copy stageFile
  have header : Prints stageFile (fun t=>t.1.file) := base₂.first
  have Y : Prints stageFile (fun t=>encode t.1.p t.1.z) := base₂.second.second.first
  have j : Prints stageFile (fun t=>tally t.2.1) := base₂.second.second.second.second.first
  have d : Prints stageFile (fun t=>tally t.1.d) := header.second.first
  have old : Prints stageFile (fun t=>t.2.2) := base₂.second.second.second.second.second
  have next := header.computes.both (advances_division.both
    (Y.computes.both (advances_power.computes.both (j.successor.computes.both
      ((old.append emits_div_digit).computes)))))
  have flag : Prints stageFile (fun t=>[decide (t.1.d-t.2.1=0)]) := by
    apply ((diff d j).ifEmpty (constant stageFile [true]) (constant stageFile [false])).congr
    intro t
    by_cases h : t.1.d-t.2.1=0 <;> simp [tally,h]
  exact base.computes.then_ ((flag.computes.append next))

private theorem pair_size (x y : W) : (pair x y).length = 2*x.length+1+y.length :=
  SharpUpper.Canonical.pair_length x y

theorem startup :
    Computes RowSeed.file (fun s=>rowState s 0) := by
  let s := copy RowSeed.file
  let p := s.first
  let d := s.second.first
  let y := s.second.second
  have z := (p.both y).then_ (prints_ordinal.reindex (fun a : RowSeed=>(a.p,a.y)))
  have one := prints_one p
  have data := (p.both d).computes.then_ (computes_seed_vector.reindex (fun a : RowSeed=>(a.p,a.d)))
  have q : Computes RowSeed.file (fun a=>(a.state 0).asData) := by
    apply data.congr
    intro a
    rw [SplitAll.data_vector]
    change words a.p (2*a.d+2) (seed a.p a.d) =
      words a.p (a.B+2) (((MainParity.printed a.d).map (Int.castRingHom (Coeff a.p))).coeff)
    unfold RowSeed.B words
    apply List.flatMap_congr
    intro i _
    exact congrArg (encode a.p) (seed_exact a.p a.d i)
  have capWord : Prints RowSeed.file (fun a=>tally a.B) := d.tallyTimes 2
  have ready := s.computes.both ((p.computes.both (capWord.computes.both q)).both
    (z.computes.both (one.computes.both ((constant RowSeed.file []).both
      (constant RowSeed.file [])).computes)))
  apply ready.congr
  intro a
  change pair a.file (pair (a.state 0).file
    (pair (encode a.p a.z) (pair (encode a.p 1) (pair [] [])))) = _
  unfold rowState stageFile
  rw [show a.pow 0=1 by simp [RowSeed.pow]]
  rfl

theorem rowState_size (s : RowSeed) (j : Nat) :
    (rowState s j).length =
      2*s.file.length+1+2*(2*s.p+1+(2*s.B+1+(s.B+2)*s.p))+1+
        (2*s.p+1)+(2*s.p+1)+(2*j+1)+j*s.p := by
  unfold rowState stageFile SplitAll.file
  rw [SplitAll.data_vector]
  simp only [pair_size,tally,List.length_replicate,encode_length,bytes,rowPrefix,RowSeed.state]
  omega

theorem computes_row :
    Computes RowSeed.file (fun s=>TrackedTable.row s.p s.d s.y) := by
  let n := fun s : RowSeed=>s.d+1
  let f := fun a : Σ s, Fin (n s)=>(a.1,a.2.val,rowPrefix a.1 a.2.val)
  have step :
      Computes (fun a : Σ s, Fin (n s)=>false::rowState a.1 a.2.val)
        (fun a=>decide (a.2.val+1=n a.1)::rowState a.1 (a.2.val+1)) := by
    apply (row_step.reindex f).congr
    intro ⟨s,j⟩
    have h : (s.d-j.val=0) ↔ j.val+1=n s := by
      have q := j.isLt
      dsimp [n] at *
      omega
    change decide (s.d-j.val=0)::stageFile (s,j.val+1,rowPrefix s j.val++
      encode s.p (TrackedTable.rowCoeff s.p s.d s.y j.val)) =
        decide (j.val+1=n s)::stageFile (s,j.val+1,rowPrefix s (j.val+1))
    rw [rowPrefix_push]
    by_cases c : s.d-j.val=0
    · rw [decide_eq_true c,decide_eq_true (h.mp c)]
    · rw [decide_eq_false c,decide_eq_false (fun r=>c (h.mpr r))]
  have base (s : RowSeed) : s.p+s.d+s.y+1 ≤ (rowState s 0).length := by
    rw [rowState_size]
    simp only [RowSeed.file,pair_size,tally,List.length_replicate]
    omega
  have loop := computes_trajectory n rowState (fun _=>Nat.zero_lt_succ _) (B:=16) (e:=2) (by
    intro s
    let L := (rowState s 0).length+1
    have c : s.d+1≤L := by have := base s; dsimp [L];omega
    have h : 1≤L := by dsimp [L];omega
    have pow : L≤L^2 := by
      rw [pow_two];exact Nat.le_mul_of_pos_right _ h
    change s.d+1≤16*L^2
    omega) (by
    intro s j hj
    let L := (rowState s 0).length+1
    have b := base s
    have p : s.p ≤ L := by dsimp [L]; omega
    have q : s.d+1 ≤ L := by dsimp [L]; omega
    have hj' : j≤s.d+1 := hj
    have u : j*s.p ≤ L^2 := by rw [pow_two]; exact Nat.mul_le_mul (hj'.trans q) p
    have l : j≤L := hj'.trans q
    have h : 1≤L := by dsimp [L];omega
    have pow : L≤L^2 := by
      rw [pow_two];exact Nat.le_mul_of_pos_right _ h
    have sizes : (rowState s j).length = (rowState s 0).length+2*j+j*s.p := by
      rw [rowState_size,rowState_size]; simp; omega
    change (rowState s j).length≤16*L^2
    omega) step
  have finish : Computes (fun s=>rowState s (n s))
    (fun s=>TrackedTable.row s.p s.d s.y) :=
    (copy (fun s=>rowState s (n s))).computes.second.second.second.second.second
  exact (startup.then_ loop).then_ finish

theorem computes_bank :
    Computes Params.file (fun q=>(TrackedLocalCall.archive q.p q.d q.Y ⟨0,Nat.zero_lt_succ _⟩).bank) :=
  computes_bank_of_row (computes_row.reindex
    (fun j : Site=>RowSeed.mk j.1.p j.1.d j.2.val))

#print axioms row_step
#print axioms startup
#print axioms computes_row
#print axioms computes_bank
end
end SharpETH.Compact.ActualTrack
