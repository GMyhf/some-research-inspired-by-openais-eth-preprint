import Paper7.NormalBarrierQuotientWalshRepeat
import Paper7.NormalBarrierQuotientWalshReuse
import Paper7.NormalBarrierQuotientWalshIntegerFile

/-! A fixed finite transition table performs all k ordinary Walsh passes.
It reads a physical unary counter and recycles the same marked digit tapes. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Repeat
open WordSimulation.MultiTape Files IntegerFile FastWalsh QuadraticVerifier
open RankReduction.Physical.Walsh.Replay

def tickets (n : ℕ) : Counter := fun z h => if h=2 then decide (0≤z ∧ z<n) else false

inductive Chain (m : Routine) (fee : ℕ) : ℕ → Layout → Layout → Prop where
  | nil (s : Layout) : Chain m fee 0 s s
  | cons {s u v : Layout} {n : ℕ} : Runs m s u fee → Chain m fee n u v → Chain m fee (n+1) s v

theorem proceed {m : Routine} {fee n : ℕ} {s d : Layout} (h : Chain m fee n s d)
    (j k : ℕ) (paid : j+n ≤ k) :
    ∃ t ≤ n*(fee+2), run (device m) (frame false (media s m.entry_) j (tickets k)) t =
      frame false (media d m.entry_) (j+n:ℕ) (tickets k) := by
  induction h generalizing j with
  | nil s => exact ⟨0,by simp,by simp [run]⟩
  | @cons s u v n first more ih =>
    have allowed : tickets k j 2 = true := by simp [tickets,show j<k by omega]
    obtain ⟨a,small,left⟩ := one m s u fee j (tickets k) allowed first
    obtain ⟨b,rest,right⟩ := ih (j+1) (by omega)
    have middle : (j:ℤ)+1 = (j+1:ℕ) := by push_cast; rfl
    rw [middle] at left
    refine ⟨a+b,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · rw [Sequential.run_add,left,right,show j+1+n=j+(n+1) by omega]

private theorem expand_size (fs : List (X (d+1) → ℤ)) : (expand fs).length = 2*fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [expand,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem stages (n : ℕ) (d cap : ℕ) (fs : List (X d → ℤ)) (room : 2^d*fs.length ≤ cap) :
    Chain reusable (16*(cap*(n+1))+16) d
      (dup (pack (n+1) (table fs))) (dup (pack (n+1) (passes d fs))) := by
  induction d with
  | zero => exact .nil _
  | succ d ih =>
    let xs := castPairs (n+1) (pairs fs)
    obtain ⟨t,lt,eq_,halt⟩ := reuse n xs
    have bill : Direct.cells n xs ≤ cap*(n+1) := by
      change xs.length*(n+1) ≤ _
      apply Nat.mul_le_mul_right
      rw [show xs.length = (pairs fs).length from List.length_map _,same_size]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ d))).trans room
    have first : Runs reusable (dup (pack (n+1) (table fs))) (dup (pack (n+1) (table (expand fs))))
        (16*(cap*(n+1))+16) := by
      rw [←IntegerFile.source,←IntegerFile.target]
      exact ⟨t,lt.trans (by omega),eq_,halt⟩
    have nextroom : 2^d*(expand fs).length ≤ cap := by
      rw [expand_size,←Nat.mul_assoc,←pow_succ]; exact room
    exact .cons first (ih (expand fs) nextroom)

theorem transform (h : X k → Bool) :
    let src := pack (k+1) (table [indicator h])
    let dst := pack (k+1) ((cube k).map (coefficient (indicator h)))
    let start := frame false (media (dup src) reusable.entry_) 0 (tickets k)
    let final_ := frame false (media (dup dst) reusable.entry_) k (tickets k)
    let budget := k*(16*(2^k*(k+1))+18)
    ∃ t ≤ budget, run (device reusable) start t = final_ ∧
      fetch (device reusable) final_ = none ∧ Contained (device reusable) start t budget := by
  let src := pack (k+1) (table [indicator h])
  let dst := pack (k+1) ((cube k).map (coefficient (indicator h)))
  let P := k*(16*(2^k*(k+1))+18)
  have seq_ := stages k k (2^k) [indicator h] (by simp)
  rw [WalshTape.transform] at seq_
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at seq_
  obtain ⟨t,price,last⟩ := proceed seq_ 0 k (by omega)
  rw [Nat.zero_add] at last
  have charge : t ≤ P := price
  refine ⟨t,charge,last,?_,?_⟩
  · rw [command]; simp [dispatch,tickets]
  · let C := frame false (media (dup src) reusable.entry_) 0 (tickets k)
    intro j le i
    have movement := reach (device reusable) C j i
    have origin : C.head i=0 := by
      refine Fin.lastCases ?_ (fun z => ?_) i <;> simp only [C,frame,media,dup,Fin.snoc_last,Fin.snoc_castSucc]
    rw [origin] at movement
    change -(P:ℤ) ≤ (run (device reusable) C j).head i ∧ (run (device reusable) C j).head i ≤ P
    omega

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Repeat

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Repeat.transform
