import Paper7.NormalBarrierOwnedHistogram
import Paper7.NormalBarrierSweep
import Paper7.NormalBarrierOwnedPins

/-! Complete deterministic sparse witness recovery from truncated roots.
The first pass reads public candidate moduli; at its chosen modulus a
single cached vector for each original bit gives every output row. -/

noncomputable section
namespace Paper7.NormalBarrier.OwnedIsolation
open Isolation OwnedLocals
variable {E S:Type*} [Fintype E] [Fintype S] [DecidableEq S] {w:ℕ}

def winning (H:Model E S w) (t:ℕ) := scan (observed H) (candidates w t)

theorem winning_ok (H:Model E S w) (W:Finset (Witness w)) (t:ℕ) (size:W.card≤t)
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) :
    let out := winning H t
    0<out.1.1 ∧ out.1.1≤cap (w*t.choose 2+1) ∧ out.1.2=observed H out.1.1 ∧ out.1.2.card=W.card ∧
      Set.InjOn (fun A:Witness w => code A%out.1.1) (W:Set _) ∧ out.2≤cap (w*t.choose 2+1)+2 := by
  obtain ⟨member,table,charge,wins⟩ := scan_ok (observed H) (candidates w t)
  change (winning H t).1.1∈_ at member
  have allowed {p:ℕ} (h:p∈2::candidates w t) : 0<p ∧ p≤cap (w*t.choose 2+1) := by
    rcases List.mem_cons.mp h with rfl|cand
    · constructor
      · decide
      · unfold cap; nlinarith [Nat.one_le_pow 2 (w*t.choose 2+1+2) (by omega)]
    · have hp := Finset.mem_filter.mp ((mem_candidates w t p).mp cand)
      exact ⟨hp.2.pos,Nat.le_of_lt_succ (Finset.mem_range.mp hp.1)⟩
  obtain ⟨pos,small⟩ := allowed member
  obtain ⟨p,hp,good⟩ := some_exact W t size
  have ppos := (Finset.mem_filter.mp hp).2.pos
  have hm := wins p (List.mem_cons_of_mem 2 ((mem_candidates w t p).mpr hp))
  change (observed H p).card≤(winning H t).1.2.card at hm
  change (winning H t).1.2=observed H (winning H t).1.1 at table
  rw [observed_eq H W odd no ppos,good] at hm
  have actual := table.trans (observed_eq H W odd no pos)
  have exactCard := Nat.le_antisymm ((congrArg Finset.card actual).le.trans (odd_card_le W _)) hm
  have inj := injective_of_exact W _ ((congrArg Finset.card actual).symm.trans exactCard)
  exact ⟨pos,small,table,exactCard,inj,charge.le.trans (Nat.add_le_add_right (candidates_size w t) 1)⟩

def bitRows (H:Model E S w) (p:ℕ) : Vector (Finset ℕ) w := Vector.ofFn (fun i => observed (pin H i) p)

def decode (rows:Vector (Finset ℕ) w) (r:ℕ) : Witness w := Finset.univ.filter (fun i => r∈rows[i.val])

theorem decode_exact (H:Model E S w) (W:Finset (Witness w)) (odd:∀A∈W,Odd (extensions H A).card)
    (no:∀A∉W,(extensions H A).card=0) {p:ℕ} (pos:0<p) (inj:Set.InjOn (fun A:Witness w => code A%p) (W:Set _))
    {A:Witness w} (inW:A∈W) : decode (bitRows H p) (code A%p)=A := by
  ext i
  obtain ⟨yes',no'⟩ := pin_parity H W odd no i
  have keep := observed_eq (pin H i) (W.filter (i∈·)) yes' no' pos
  have fiberEq : fiber (W.filter (i∈·)) p (code A%p)=(fiber W p (code A%p)).filter (i∈·) := by
    ext B; simp [fiber,and_right_comm,and_assoc]
  simp only [decode,Finset.mem_filter,Finset.mem_univ,true_and,bitRows,Vector.getElem_ofFn,keep,oddSet,
    Finset.mem_range,Nat.mod_lt _ pos,fiberEq,singleton_fiber W p inj inW]
  rw [show ({A}:Finset (Witness w)).filter (i∈·)=if i∈A then {A} else ∅ by
    split_ifs with h
    · apply Finset.filter_true_of_mem; simpa using h
    · apply Finset.filter_false_of_mem; simpa using h]
  by_cases bit:i∈A <;> simp [bit]

/-- The result contains the count, the actual set of decoded words,
and the number of complete truncated-ring root queries. -/
def recoverWitnesses (H:Model E S w) (t:ℕ) : ℕ×Finset (Witness w)×ℕ :=
  let (best,n) := winning H t
  let rows := bitRows H best.1
  (best.2.card,best.2.image (decode rows),n+rows.size)

theorem recovery_correct (H:Model E S w) (W:Finset (Witness w)) (t:ℕ) (size:W.card≤t)
    (odd:∀A∈W,Odd (extensions H A).card) (no:∀A∉W,(extensions H A).card=0) :
    (recoverWitnesses H t).1=W.card ∧ (recoverWitnesses H t).2.1=W ∧
      (recoverWitnesses H t).2.2≤cap (w*t.choose 2+1)+2+w := by
  obtain ⟨pos,_,row,card,inj,price⟩ := winning_ok H W t size odd no
  have live := row.trans ((observed_eq H W odd no pos).trans (all_odd_of_separated W pos inj))
  dsimp only [recoverWitnesses]
  refine ⟨card,?_,Nat.add_le_add_right price w⟩
  rw [live]
  apply Finset.Subset.antisymm
  · intro A ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hr
    rwa [decode_exact H W odd no pos inj hB]
  · intro A inW
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ inW,decode_exact H W odd no pos inj inW⟩

end Paper7.NormalBarrier.OwnedIsolation

#print axioms Paper7.NormalBarrier.OwnedIsolation.recovery_correct
