import SupportDecodeFast

/-! Pure state path invariant for the uniform binary unrank loop.
This layer supplies trajectory semantics to one physical loop compiler,
not a per-input program or an exponentially sized lookup menu. -/
namespace SharpETH.Compact.UnrankTrajectory

structure Cell where
  need : Nat
  rank : Nat
  bits : List Bool
deriving DecidableEq

def cutoff (a d : Nat) := if d=0 then 0 else a.choose (d-1)

def next (a : Nat) (s : Cell) : Cell :=
  let q := cutoff a s.need
  if s.rank < q then ⟨s.need-1,s.rank,s.bits++[true]⟩
  else ⟨s.need,s.rank-q,s.bits++[false]⟩

def run (n : Nat) (s : Cell) : Nat → Cell
  | 0 => s
  | i+1 => if i<n then next (n-(i+1)) (run n s i) else run n s i

theorem next_need (a : Nat) (s : Cell) : (next a s).need≤s.need := by
  simp only [next]
  split <;> simp

theorem next_rank (a : Nat) (s : Cell) : (next a s).rank≤s.rank := by
  simp only [next]
  split <;> simp

theorem next_bits_size (a : Nat) (s : Cell) : (next a s).bits.length=s.bits.length+1 := by
  simp only [next]
  split <;> simp

theorem run_bounded (n : Nat) (s : Cell) (i : Nat) :
    (run n s i).need≤s.need ∧ (run n s i).rank≤s.rank ∧
    (run n s i).bits.length≤s.bits.length+i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [run]
    split
    · exact ⟨(next_need ..).trans ih.1,(next_rank ..).trans ih.2.1,
        (next_bits_size ..).le.trans (Nat.succ_le_succ ih.2.2)⟩
    · exact ⟨ih.1,ih.2.1,ih.2.2.trans (by omega)⟩

theorem shift (n : Nat) (s : Cell) (j : Nat) :
    run (n+1) s (j+1) = run n (next n s) j := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [run,ih,run]
    have e : (n+1)-(j+1+1)=n-(j+1) := by omega
    have i : j+1<n+1 ↔ j<n := by omega
    simp only [e,i]

theorem take_exact (w : ChoiceWord n d) (pre : List Bool) :
    next n ⟨d+1,(ChoiceWord.take w).rank,pre⟩ =
      ⟨d,w.rank,pre++[true]⟩ := by
  simp [next,cutoff,ChoiceWord.rank,w.rank_lt]

theorem skip_exact (w : ChoiceWord n d) (pre : List Bool) :
    next n ⟨d,(ChoiceWord.skip w).rank,pre⟩ =
      ⟨d,w.rank,pre++[false]⟩ := by
  cases d with
  | zero => simp [next,cutoff,ChoiceWord.rank,ChoiceWord.offset]
  | succ d =>
    have h : ¬ n.choose d + w.rank < n.choose d := by omega
    simp [next,cutoff,ChoiceWord.rank,ChoiceWord.offset,h]

theorem final {n d : Nat} (w : ChoiceWord n d) (pre : List Bool) :
    run n ⟨d,w.rank,pre⟩ n = ⟨0,0,pre++w.bits⟩ := by
  induction w generalizing pre with
  | nil => simp [run,ChoiceWord.rank,ChoiceWord.bits]
  | @take n d w ih =>
    rw [shift,take_exact,ih]
    simp [ChoiceWord.bits,List.append_assoc]
  | @skip n d w ih =>
    rw [shift,skip_exact,ih]
    simp [ChoiceWord.bits,List.append_assoc]

theorem final_extra {n d : Nat} (w : ChoiceWord n d) :
    run n ⟨d,w.rank,[]⟩ (n+1) = ⟨0,0,w.bits⟩ := by
  rw [run,if_neg (Nat.lt_irrefl n),final]
  rfl

#print axioms run_bounded
#print axioms final
#print axioms final_extra
end SharpETH.Compact.UnrankTrajectory
