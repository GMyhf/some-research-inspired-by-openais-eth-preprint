import Paper7.CircuitOracleCounting
import Mathlib.Data.Fin.Tuple.Basic

/-! Execute all original row computations on the very same table.
Discard local transitions only for counting raw inspections. Each
remaining node is an original adaptive call, including duplicates. -/

namespace Paper7.CircuitLanguages.Hidden
open ReductionCalls

inductive Tree (A O : Type) where
  | done (v : O)
  | call (a : A) (next : Bool→Tree A O)

namespace Tree
variable {S A O D : Type}

def ofPlan : Plan S A Bool O→Tree A O
  | .done _ b => .done b
  | .localStep _ p => ofPlan p
  | .call _ a f => .call a (fun b => ofPlan (f b))

def value (table : A→Bool) : Tree A O→O
  | .done v => v
  | .call a f => value table (f (table a))

def reads (table : A→Bool) : Tree A O→ℕ
  | .done _ => 0
  | .call a f => reads table (f (table a))+1

theorem ofPlan_exact (p : Plan S A Bool O) (table : A→Bool) :
    value table (ofPlan p)=result table p ∧ reads table (ofPlan p)=(queries table p).length := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | localStep _ _ ih => exact ih
  | call _ a _ ih => exact ⟨(ih (table a)).1,congrArg (·+1) (ih (table a)).2⟩

def bind (p : Tree A O) (k : O→Tree A D) : Tree A D :=
  match p with
  | .done v => k v
  | .call a f => .call a (fun b => bind (f b) k)

theorem bind_exact (table : A→Bool) (p : Tree A O) (k : O→Tree A D) :
    value table (bind p k)=value table (k (value table p)) ∧
    reads table (bind p k)=reads table p+reads table (k (value table p)) := by
  induction p with
  | done => simp [value,reads,bind]
  | call a _ ih =>
    obtain ⟨out,trace⟩ := ih (table a)
    exact ⟨out,by simp only [bind,reads,value]; omega⟩

def gather : (n : ℕ)→(Fin n→Tree A Bool)→Tree A (Flags n)
  | 0,_ => .done Fin.elim0
  | n+1,row => bind (row 0) (fun b => bind (gather n (fun j => row j.succ)) (fun bs => .done (Fin.cons b bs)))

theorem gather_exact (table : A→Bool) (n : ℕ) (row : Fin n→Tree A Bool) (T : ℕ)
    (budget : ∀i,reads table (row i)≤T) :
    (∀i,value table (gather n row) i=value table (row i)) ∧ reads table (gather n row)≤n*T := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,Nat.zero_le _⟩
  | succ n ih =>
    let rest := gather n (fun j => row j.succ)
    let add (b : Bool) : Tree A (Flags (n+1)) := bind rest (fun bs => .done (Fin.cons b bs))
    have head := bind_exact table (row 0) add
    have tail (b : Bool) := bind_exact table rest (fun bs => (.done (Fin.cons b bs) : Tree A (Flags (n+1))))
    obtain ⟨values,cost⟩ := ih (fun j => row j.succ) (fun i => budget i.succ)
    change (∀i,value table (bind (row 0) add) i=_) ∧ reads table (bind (row 0) add)≤_
    constructor
    · intro i
      rw [head.1,(tail _).1]
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · exact values j
    · rw [head.2,(tail _).2,Nat.succ_mul]
      change _ + (reads table rest+0)≤_
      have first := budget 0
      change reads table rest≤n*T at cost
      omega

def routine (fallback : O) : Routine A (Tree A O) O where
  query
    | .done _ => none
    | .call a _ => some a
  resume
    | .done v,_ => .done v
    | .call _ f,b => f b
  output
    | .done v => v
    | .call _ _ => fallback

theorem raw_shift (R : Routine A S O) (s : S) (table : A→Bool) (i : ℕ) :
    R.raw s table (i+1)=R.raw (R.resume s ((R.query s).any table)) table i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Routine.raw] at ih ⊢; rw [ih]

theorem raw_done (fallback v : O) (table : A→Bool) (Q : ℕ) :
    (routine fallback).raw (.done v) table Q=.done v := by
  induction Q with
  | zero => rfl
  | succ Q ih => rw [Routine.raw,ih]; rfl

theorem raw_value (fallback : O) (p : Tree A O) (table : A→Bool) (Q : ℕ)
    (bounded : reads table p≤Q) :
    ((routine fallback).output ((routine fallback).raw p table Q))=value table p := by
  induction p generalizing Q with
  | done v => rw [raw_done]; rfl
  | call a f ih =>
    cases Q with
    | zero => simp [reads] at bounded
    | succ Q =>
      rw [raw_shift]
      exact ih (table a) Q (by simpa only [reads,Nat.add_le_add_iff_right] using bounded)

end Tree
end Paper7.CircuitLanguages.Hidden
#print axioms Paper7.CircuitLanguages.Hidden.Tree.ofPlan_exact
#print axioms Paper7.CircuitLanguages.Hidden.Tree.gather_exact
#print axioms Paper7.CircuitLanguages.Hidden.Tree.raw_value
