import CanonicalOccurrence

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.NativeDfsControl.Files
open Paper7.ReductionLanguages
open SharpUpper.Canonical.Loop

abbrev UState := Nat × Nat × Rows × Word
def stepWord (i rem : Nat) (rows : Rows) (acc : Word) :=
  pair (body rows) (pair (tally i) (pair (tally rem) acc))
def UState.file (s : UState) := stepWord s.1 s.2.1 s.2.2.1 s.2.2.2

def absentTicks (rows : Rows) (i : Nat) : Word := if appears rows i then [] else [true]
def UState.advance (s : UState) : UState :=
  (s.1+1,s.2.1-1,s.2.2.1,s.2.2.2++if s.2.1=0 then [] else absentTicks s.2.2.1 s.1)

theorem computes_unused_step :
    Computes (fun s : UState => false::s.file)
      (fun s => decide (s.2.1=0) :: s.advance.file) := by
  let src := fun s : UState => false::s.file
  have p : Prints src UState.file := dropOne (fun _ : UState => false) UState.file
  have b : Prints src (fun s => body s.2.2.1) := p.first
  have i : Prints src (fun s => tally s.1) := p.second.first
  have r : Prints src (fun s => tally s.2.1) := p.second.second.first
  have a : Prints src (fun s => s.2.2.2) := p.second.second.second
  have q := (i.both b).computes.then_ (computes_formula_hit.reindex
    (fun s : UState => (s.1,s.2.2.1)))
  have bit : Computes src (fun s=>absentTicks s.2.2.1 s.1) := by
    apply (q.then_ (substitute (fun s : UState => [appears s.2.2.1 s.1])
      (fun b => if b then [] else [true])).computes).congr
    intro s
    simp [absentTicks]
  have nextA : Computes src (fun s=>s.2.2.2++if s.2.1=0 then [] else absentTicks s.2.2.1 s.1) := by
    apply (Computes.selectEmpty r.computes a.computes (a.computes.append bit)).congr
    intro s
    by_cases h : s.2.1=0 <;> simp [tally,h]
  have nextR : Prints src (fun s=>tally (s.2.1-1)) :=
    (r.both (constant src [true])).then_ (difference
      (fun s : UState=>tally s.2.1) (fun _ =>[true])) |>.congr (by intro s; simp [tally,Paper7.NativeDfsControl.Files.tally])
  have ack : Prints src (fun s=>[decide (s.2.1=0)]) := by
    apply (r.ifEmpty (constant src [true]) (constant src [false])).congr
    intro s
    by_cases h : s.2.1=0 <;> simp [tally,h]
  have file := b.computes.both (i.successor.computes.both (nextR.computes.both nextA))
  exact ack.computes.append file

def absentPrefix (rows : Rows) (j : Nat) := (List.range j).flatMap (absentTicks rows)

theorem absentPrefix_length (rows : Rows) (j : Nat) :
    (absentPrefix rows j).length ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [absentPrefix,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append]
    have h : (absentTicks rows j).length ≤ 1 := by unfold absentTicks; split <;> decide
    change (absentPrefix rows j).length+(absentTicks rows j).length ≤ _
    omega

theorem absentPrefix_exact (n : Nat) (rows : Rows) :
    absentPrefix rows n = tally (unused n rows) := by
  unfold absentPrefix unused usedMask
  rw [← ticks_unused,List.flatMap_map]
  rfl

theorem unused_eq_filterRange (n : Nat) (rows : Rows) :
    unused n rows = ((List.range n).filter (fun v => !(appears rows v))).length := by
  simp [unused,usedMask,List.filter_map,Function.comp_def]

theorem computes_unused :
    Computes (fun a : Nat × Rows => source a.1 a.2)
      (fun a => tally (unused a.1 a.2)) := by
  let states := fun (a : Nat × Rows) j => stepWord j (a.1-j) a.2
    (absentPrefix a.2 (min a.1 j))
  let count := fun a : Nat × Rows => a.1+1
  have step :
      Computes (fun p : Σ a, Fin (count a) => false::states p.1 p.2.val)
        (fun p => decide (p.2.val+1=count p.1)::states p.1 (p.2.val+1)) := by
    let f := fun p : Σ a, Fin (count a) => (p.2.val,p.1.1-p.2.val,p.1.2,
      absentPrefix p.1.2 (min p.1.1 p.2.val))
    apply (computes_unused_step.reindex f).congr
    intro ⟨⟨n,rows⟩,j⟩
    have jle : j.val≤n := Nat.le_of_lt_succ j.isLt
    have count_eq : (n-j.val=0) ↔ j.val+1=count (n,rows) := by dsimp [count]; omega
    have r : n-j.val-1=n-(j.val+1) := by omega
    have a : absentPrefix rows (min n j.val)++(if n-j.val=0 then [] else absentTicks rows j.val) =
        absentPrefix rows (min n (j.val+1)) := by
      by_cases e : j.val=n
      · simp [e]
      · have lt : j.val<n := by omega
        have h : n-j.val≠0 := by omega
        rw [if_neg h, min_eq_right jle, min_eq_right (by omega)]
        simp [absentPrefix,List.range_succ,List.flatMap_append]
    change decide (n-j.val=0) :: stepWord (j.val+1) (n-j.val-1) rows
      (absentPrefix rows (min n j.val)++(if n-j.val=0 then [] else absentTicks rows j.val)) =
      decide (j.val+1=count (n,rows)) :: stepWord (j.val+1) (n-(j.val+1)) rows
        (absentPrefix rows (min n (j.val+1)))
    rw [r,a,show decide (n-j.val=0)=decide (j.val+1=count (n,rows)) by simp [count_eq]]
  have base (a : Nat × Rows) : a.1+(body a.2).length ≤ (states a 0).length := by
    simp [states,stepWord,pair_length,tally,absentPrefix]; omega
  have loop := computes_trajectory count states (fun _=>Nat.zero_lt_succ _) (B:=6) (e:=1)
    (by intro a; have h:=base a; simp [count,pow_one]; omega) (by
      intro a j hj
      have h := base a
      have k := absentPrefix_length a.2 (min a.1 j)
      have jle : j≤a.1+1 := hj
      change (stepWord j (a.1-j) a.2 (absentPrefix a.2 (min a.1 j))).length ≤ _
      simp only [stepWord,pair_length,tally,List.length_replicate,pow_one]
      omega) step
  let src := fun a : Nat × Rows => source a.1 a.2
  have start : Computes src (fun a=>states a 0) := by
    apply (prints_declared_and_body.second.both ((constant src []).both
      (prints_declared_count.both (constant src [])))).computes.congr
    intro a
    simp [states,stepWord,absentPrefix]
    rfl
  have get : Computes (fun a => states a (count a)) (fun a => tally (unused a.1 a.2)) := by
    let final_ := fun a : Nat × Rows => stepWord (a.1+1) 0 a.2 (tally (unused a.1 a.2))
    have h : Computes final_ (fun a => tally (unused a.1 a.2)) :=
      (copy final_).computes.second.second.second
    have eq (a : Nat × Rows) : states a (count a)=final_ a := by
      simp [states,count,final_,absentPrefix_exact]
    obtain ⟨D,o,A,e,h⟩ := h
    exact ⟨D,o,A,e,by intro a; dsimp only; rw [eq a]; exact h a⟩
  exact (start.then_ loop).then_ get

#print axioms computes_unused_step
#print axioms computes_unused
end SharpUpper.Canonical.Physical.CPCursor
