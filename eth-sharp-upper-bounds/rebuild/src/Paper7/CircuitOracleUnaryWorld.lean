import Paper7.CircuitOracleUnaryLengths

/-! Stage every ordinary machine and every positive witness exponent
on the same oracle. Search for integer row lengths, modify at most
one raw address, and compute each final bit after sufficiently many
finite freezes. No advice is available to any deciding machine. -/

namespace Paper7.CircuitLanguages.Relativized.UnaryStage
open Probes

def task (s : ℕ) : Packed×ℕ :=
  (Encodable.decode (α:=Packed×ℕ) (Nat.unpair s).1).getD (⟨1,2,trivialMachine⟩,0)

theorem task_fair (m : Packed) (k cutoff : ℕ) : ∃s,cutoff≤s ∧ task s=(m,k) := by
  exact ⟨Nat.pair (Encodable.encode (m,k)) cutoff,Nat.right_le_pair ..,by simp [task]⟩

def power (s : ℕ) := (task s).2+1
def nextN (a : Exponent) (s prev : ℕ) := length a prev (power s) (Nat.succ_pos _)
def nextT (a : Exponent) (s prev : ℕ) := a.stageTime ((nextN a s prev)^power s)

def limit (a : Exponent) : ℕ→ℕ
  | 0 => 0
  | s+1 => nextT a s (limit a s)

def N (a : Exponent) (s : ℕ) := nextN a s (limit a s)
def witness (a : Exponent) (s : ℕ) := (N a s)^power s
def name (a : Exponent) (s : ℕ) := row (power s) (N a s)
def work (a : Exponent) (s : ℕ) := execution (CircuitScheme.scheme a.ticks) (task s).1.2.2 (unary (N a s)) (limit a (s+1))

def table (a : Exponent) : ℕ→Raw→Bool
  | 0 => fun _ => false
  | s+1 => patch (table a s) (name a s) (witness a s) (work a s)

theorem valid (a : Exponent) (s : ℕ) : eligible a (limit a s) (power s) (N a s) :=
  chosen a _ _ (Nat.succ_pos _)

theorem fit (a : Exponent) (s : ℕ) : 2*(name a s).length+2+witness a s≤limit a (s+1) :=
  (valid a s).2.2.2

theorem row_late (a : Exponent) (s : ℕ) : limit a s<(name a s).length := by
  have late := (valid a s).1
  simp only [name,row,List.length_append,List.length_replicate]
  omega

theorem growing (a : Exponent) (s : ℕ) : limit a s<limit a (s+1) := by
  have now := fit a s
  have past := row_late a s
  omega

theorem mono (a : Exponent) : Monotone (limit a) := monotone_nat_of_le_succ (fun s => (growing a s).le)

theorem at_least (a : Exponent) (s : ℕ) : s≤limit a s := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih => exact Nat.succ_le_of_lt (ih.trans_lt (growing a s))

theorem bounded (a : Exponent) (s : ℕ) : ∀v : Raw,limit a s<(raw v.1 v.2).length → table a s v=false := by
  induction s with
  | zero => exact fun _ _ => rfl
  | succ s ih => exact supported _ _ _ _ _ (fun v big => ih v ((growing a s).trans big)) (fit a s)

theorem prefix_eq (a : Exponent) (s t : ℕ) (later : s≤t) (v : Raw) (short : (raw v.1 v.2).length≤limit a s) :
    table a t v=table a s v := by
  induction t, later using Nat.le_induction with
  | base => rfl
  | succ t le ih =>
    have late := (mono a le).trans_lt (row_late a t)
    exact (before _ _ _ _ v (by omega)).trans ih

def completed (a : Exponent) (v : Raw) := table a (raw v.1 v.2).length v

theorem frozen (a : Exponent) (s : ℕ) (v : Raw) (short : (raw v.1 v.2).length≤limit a s) :
    table a s v=completed a v := by
  let length := (raw v.1 v.2).length
  exact (prefix_eq a s (max length s) (Nat.le_max_right ..) v short).symm.trans
    (prefix_eq a length _ (Nat.le_max_left ..) v (at_least a length))

theorem failed (a : Exponent) (s : ℕ) :
    (task s).1.2.2.readout ((task s).1.2.2.execute ((CircuitScheme.scheme a.ticks).oracle (completed a)) 0
      ((task s).1.2.2.initial (unary (N a s))) (limit a (s+1)))≠nonempty (completed a) (name a s) (witness a s) := by
  have h := valid a s
  have fresh (i : Fin (2^witness a s)) : table a s (site (name a s) (witness a s) i)=false := by
    apply bounded
    rw [size]
    have later := row_late a s
    omega
  exact error a (task s).1.2.2 (N a s) (power s) (witness a s) (table a s) (Nat.one_le_pow _ _ h.2.1)
    (large_power a _ h.2.2.1) fresh (fit a s) (completed a) (frozen a (s+1))

theorem diagonal (a : Exponent) (M : Packed) (k cutoff : ℕ) :
    ∃n,cutoff≤n ∧ M.2.2.readout (M.2.2.execute ((CircuitScheme.scheme a.ticks).oracle (completed a)) 0
      (M.2.2.initial (unary n)) (a.stageTime (n^(k+1))))≠nonempty (completed a) (row (k+1) n) (n^(k+1)) := by
  obtain ⟨s,late,chosen⟩ := task_fair M k cutoff
  refine ⟨N a s,(late.trans (at_least a s)).trans (valid a s).1.le,?_⟩
  have bad := failed a s
  change (task s).1.2.2.readout ((task s).1.2.2.execute _ 0 ((task s).1.2.2.initial (unary (N a s)))
    (a.stageTime ((N a s)^((task s).2+1))))≠nonempty (completed a) (row ((task s).2+1) (N a s)) ((N a s)^((task s).2+1)) at bad
  rw [chosen] at bad
  exact bad

end Paper7.CircuitLanguages.Relativized.UnaryStage
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.frozen
#print axioms Paper7.CircuitLanguages.Relativized.UnaryStage.diagonal
