import CanonicalDegrees

/-! Actual deterministic high-incidence classification from canonical ragged
input and one measured cutoff. Does not assume a supplied degree profile. -/
namespace SharpETH.Compact.CanonicalDegrees
open Paper7.NativeDfsControl.Files (Prints Computes constant fst_ snd_ difference copy)
open Paper7.ReductionLanguages
open SharpUpper.Canonical
open SharpUpper.Canonical.Physical.CPCursor (body)
open SharpETH.Compact.ActualTrack

structure Split where
  n : Nat
  rows : Rows
  cutoff : Nat

def Split.file (a : Split) := SharpUpper.Canonical.pair (tally a.cutoff) (source a.n a.rows)
def Split.ctx (a : Split) := SharpUpper.Canonical.pair (tally a.n) (SharpUpper.Canonical.pair (tally a.cutoff) (body a.rows))
def Split.high (a : Split) := (List.range a.n).map (fun v=>decide (a.cutoff<degree a.rows v))

theorem high_executes : Computes Split.file Split.high := by
  let src := fun a : Split × Nat => SharpUpper.Canonical.pair a.1.ctx (tally a.2)
  have pos : Prints src (fun a : Split × Nat=>tally a.2) := snd_ _ _
  have front : Prints src (fun a : Split × Nat=>a.1.ctx) := fst_ _ _
  have n : Prints src (fun a : Split × Nat=>tally a.1.n) := front.first
  have cutoff : Prints src (fun a : Split × Nat=>tally a.1.cutoff) := front.second.first
  have rs : Prints src (fun a : Split × Nat=>body a.1.rows) := front.second.second
  have d := (pos.both rs).computes.then_ (degree_one.reindex
    (fun a : Split × Nat => (a.2,a.1.rows)))
  have diff := difference (fun a : Split × Nat=>tally (degree a.1.rows a.2))
    (fun a=>tally a.1.cutoff)
  have excess := (d.both cutoff.computes).then_ diff.computes
  have mark : Computes src (fun a=>[decide (a.1.cutoff<degree a.1.rows a.2)]) := by
    apply (Loop.Computes.selectEmpty excess (constant src [false]).computes
      (constant src [true]).computes).congr
    intro a
    by_cases h : a.1.cutoff<degree a.1.rows a.2
    · simp [h,tally,Paper7.NativeDfsControl.Files.tally,show degree a.1.rows a.2-a.1.cutoff≠0 by omega]
    · simp [h,tally,Paper7.NativeDfsControl.Files.tally,show degree a.1.rows a.2-a.1.cutoff=0 by omega]
  let row := fun (a : Split) v => if v<a.n then [decide (a.cutoff<degree a.rows v)] else []
  let rem := (n.both pos).then_ (difference (fun a : Split × Nat=>tally a.1.n) (fun a=>tally a.2))
  have bit : Computes src (fun a=>row a.1 a.2) := by
    apply (Loop.Computes.selectEmpty rem.computes (constant src []).computes mark).congr
    intro a
    by_cases h : a.2<a.1.n
    · simp [row,h,tally,Paper7.NativeDfsControl.Files.tally,show a.1.n-a.2≠0 by omega]
    · simp [row,h,tally,Paper7.NativeDfsControl.Files.tally,show a.1.n-a.2=0 by omega]
  have run := gather Split.ctx Split.n row bit
  have raw := copy Split.file
  have sz := raw.second.then_ (prints_declared_and_body.reindex (fun a : Split => (a.n,a.rows)))
  have begin_ : Prints Split.file (fun a=>limitInput a.n a.ctx) :=
    sz.first.both (sz.first.both (raw.first.both sz.second))
  apply (begin_.computes.then_ run).congr
  intro a
  unfold gathered Split.high
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
  simp only [row,lt_irrefl,if_false,List.append_nil]
  have only (xs : List Nat) (range : ∀v∈xs,v<a.n) :
      xs.flatMap (row a) = xs.map (fun v=>decide (a.cutoff<degree a.rows v)) := by
    induction xs with
    | nil => rfl
    | cons v xs ih =>
      have hv := range v (by simp)
      simp only [List.flatMap_cons,List.map_cons,row,if_pos hv,List.singleton_append]
      exact congrArg _ (ih (fun u hu=>range u (by simp [hu])))
  exact only _ (fun v hv=>List.mem_range.mp hv)
def Split.total (a : Split) := ((List.range a.n).map (degree a.rows)).sum

theorem high_budget (a : Split) :
    (a.cutoff+1)*(a.high.countP id) ≤ a.total := by
  have bound (xs : List Nat) : (a.cutoff+1) *
      ((xs.map (fun v=>decide (a.cutoff<degree a.rows v))).countP id) ≤
        (xs.map (degree a.rows)).sum := by
    induction xs with
    | nil => simp
    | cons v xs ih =>
      by_cases h : a.cutoff<degree a.rows v
      · simp only [List.map_cons,List.countP_cons,id_eq,decide_eq_true h,if_true,List.sum_cons]
        rw [Nat.mul_add,Nat.mul_one]
        omega
      · simpa [h] using ih.trans (Nat.le_add_left ((xs.map (degree a.rows)).sum) (degree a.rows v))
  exact bound _

theorem high_length (a : Split) : a.high.length=a.n := by simp [Split.high]

#print axioms high_length
#print axioms high_budget
#print axioms high_executes
end SharpETH.Compact.CanonicalDegrees





