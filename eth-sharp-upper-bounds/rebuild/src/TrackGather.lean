import CanonicalLoop
import CanonicalRagged
import Paper7.NativeDfsComparedFields

namespace SharpETH.Compact.ActualTrack
open Paper7 NativeDfsControl.Files SharpUpper.Canonical.Loop
open ReductionLanguages

abbrev Wd := List Bool
private theorem pair_size (a b : Wd) : (pair a b).length = 2*a.length+1+b.length :=
  SharpUpper.Canonical.pair_length a b
def limitInput (n : Nat) (w : Wd) := pair (tally n) w
def gatherState (n : Nat) (w : Wd) (i : Nat) (acc : Wd) :=
  pair (limitInput n w) (pair (tally i) acc)

def gathered {α : Type} (r : α → Nat → Wd) (a : α) (j : Nat) :=
  (List.range j).flatMap (r a)

theorem gathered_bound {α : Type} (r : α → Nat → Wd) (a : α) (j B : Nat)
    (h : ∀ i<j, (r a i).length≤B) :
    (gathered r a j).length≤j*B := by
  induction j with
  | zero => simp [gathered]
  | succ j ih =>
    have prev := ih (fun i hi=>h i (by omega))
    have cb := h j (by omega)
    rw [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add prev cb

/-- The ordered concatenation is generated from the actual measured index,
not from an external list of its values. `Compute` can write a binary residue
word or any other polynomial-size file; counters alone are unary. -/
theorem gather {α : Type} (w : α → Wd) (n : α → Nat) (r : α → Nat → Wd)
    (compute : Computes (fun a : α × Nat => pair (w a.1) (tally a.2))
      (fun a=>r a.1 a.2)) :
    Computes (fun a => limitInput (n a) (w a))
      (fun a=>gathered r a (n a+1)) := by
  obtain ⟨A,d,localSize⟩ := compute.size_bound
  let tr := fun a j => gatherState (n a) (w a) j (gathered r a j)
  let N := fun a => n a+1
  let α₁ := α × Nat × Wd
  let src := fun a : α₁ => false::gatherState (n a.1) (w a.1) a.2.1 a.2.2
  have s : Prints src (fun a=>gatherState (n a.1) (w a.1) a.2.1 a.2.2) :=
    dropOne (fun _ : α₁ => false) _
  have f := s.first
  have num : Prints src (fun a=>tally (n a.1)) := f.first
  have data : Prints src (fun a=>w a.1) := f.second
  have i : Prints src (fun a=>tally a.2.1) := s.second.first
  have acc : Prints src (fun a=>a.2.2) := s.second.second
  have next_ := (data.both i).computes.then_ (compute.reindex (fun a : α₁ => (a.1,a.2.1)))
  have ret := f.computes.both (i.successor.computes.both (acc.computes.append next_))
  have delta := (num.both i).then_ (difference (fun a : α₁ => tally (n a.1)) (fun a=>tally a.2.1))
  let tag := fun a : α₁ => decide (n a.1-a.2.1=0)
  have flag : Prints src (fun a=>[tag a]) := by
    apply (delta.ifEmpty (constant src [true]) (constant src [false])).congr
    intro a
    change (if (tally ((tally (n a.1)).length-(tally a.2.1).length)).length=0 then [true] else [false]) = _
    simp only [tag,tally,List.length_replicate]
    split <;> simp_all
  let fun_ := fun a : Σ u,Fin (N u) => (a.1,a.2.val,gathered r a.1 a.2.val)
  have step :
      Computes (fun a : Σ u, Fin (N u) => false::tr a.1 a.2.val)
        (fun a=> decide (a.2.val+1=N a.1)::tr a.1 (a.2.val+1)) := by
    apply ((flag.computes.append ret).reindex fun_).congr
    intro ⟨a,j⟩
    have e : (n a-j.val=0) ↔ j.val+1=N a := by
      have le := j.isLt
      dsimp [N] at *; omega
    have g : gathered r a (j.val+1) = gathered r a j.val++r a j.val := by
      rw [gathered,List.range_succ,List.flatMap_append,List.flatMap_singleton]
      rfl
    change decide (n a-j.val=0)::gatherState (n a) (w a) (j.val+1)
      (gathered r a j.val++r a j.val) = decide (j.val+1=N a)::gatherState (n a) (w a) (j.val+1)
      (gathered r a (j.val+1))
    rw [g]
    by_cases h : n a-j.val=0
    · rw [decide_eq_true h,decide_eq_true (e.mp h)]
    · rw [decide_eq_false h,decide_eq_false (fun z=>h (e.mpr z))]
  have base (a : α) : (w a).length+n a+1 ≤ (tr a 0).length := by
    simp [tr,gatherState,limitInput,gathered,tally,pair_size]
    omega
  have poly : PolyBound (fun s=>10*(s+1)+(s+1)*(A*(4*(s+1))^d)) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨M,e,hM⟩ := poly
  have valid := computes_trajectory N tr (fun _=>Nat.zero_lt_succ _) (B:=M) (e:=e) (by
      intro a
      have b := base a
      have cap : 10*((tr a 0).length+1)+((tr a 0).length+1)*(A*(4*((tr a 0).length+1))^d)≤M*((tr a 0).length+1)^e := hM _
      dsimp [N]
      omega) (by
      intro a j hj
      let u := (tr a 0).length
      have b : (w a).length+n a+1≤u := base a
      have cp : 10*(u+1)+(u+1)*(A*(4*(u+1))^d) ≤ M*(u+1)^e := hM _
      have jle : j≤n a+1 := hj
      have h : ∀ i<j, (r a i).length ≤ A*(4*(u+1))^d := by
        intro i hi
        apply (localSize (a,i)).trans
        apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_left
        simp only [pair_size,tally,List.length_replicate]
        omega
      have k := (gathered_bound r a j (A*(4*(u+1))^d) h).trans
        (Nat.mul_le_mul_right _ (show j≤u+1 by omega))
      change (gatherState (n a) (w a) j (gathered r a j)).length ≤ M*(u+1)^e
      simp only [gatherState,limitInput,pair_size,tally,List.length_replicate]
      omega) step
  have first : Computes (fun a=>limitInput (n a) (w a)) (fun a=>tr a 0) :=
    ((copy (fun a=>limitInput (n a) (w a))).both
      ((constant _ []).both (constant _ []))).computes
  have last : Computes (fun a=>tr a (N a)) (fun a=>gathered r a (n a+1)) :=
    (copy (fun a=>tr a (N a))).computes.second.second
  exact (first.then_ valid).then_ last

#print axioms gather
end SharpETH.Compact.ActualTrack
