import Paper7.AlgebraPermissionDiracPaths

/-! The actual two-edge reversal closing an indexed path. -/
namespace Paper7.PermissionDirac
open Function Finset Equiv
open scoped Classical
variable {V : Type} {R : V → V → Prop} {m : ℕ}

def turn (k : ℕ) (_hk : k+1<m) (i : Fin m) : Fin m :=
  if h : i.val≤k then i else ⟨m+k-i.val,by have := i.isLt;omega⟩

theorem turn_twice (k : ℕ) (hk : k+1<m) : Involutive (turn k hk) := by
  intro i
  by_cases h : i.val≤k
  · simp [turn,h]
  · have hi := i.isLt
    have h' : ¬m+k-i.val≤k := by omega
    simp only [turn,dif_neg h,dif_neg h']
    apply Fin.ext
    dsimp
    omega

def turnPerm (k : ℕ) (hk : k+1<m) : Equiv.Perm (Fin m) :=
  ⟨turn k hk,turn k hk,turn_twice k hk,turn_twice k hk⟩

def turned (f : Fin m ↪ V) (k : ℕ) (hk : k+1<m) : Fin m ↪ V :=
  (turnPerm k hk).toEmbedding.trans f

theorem turn_low (k : ℕ) (hk : k+1<m) (i : Fin m) (h : i.val≤k) :
    turn k hk i=i := dif_pos h

theorem turn_high (k : ℕ) (hk : k+1<m) (i : Fin m) (h : k < i.val) :
    (turn k hk i).val=m+k-i.val := by simp [turn,show ¬i.val≤k by omega]

theorem close_path [NeZero m] (symmetric : Symmetric R) (f : Fin m ↪ V)
    (path : Path R f) (k : ℕ) (hk : k+1<m)
    (first : R (f ⟨0,by omega⟩) (f ⟨k+1,hk⟩))
    (last : R (f ⟨m-1,by omega⟩) (f ⟨k,by omega⟩)) :
    Cycle R (turned f k hk) := by
  intro i
  change R (f (turn k hk i)) (f (turn k hk (i+1)))
  have hi := i.isLt
  by_cases forward : i.val+1<m
  · have step : (i+1).val=i.val+1 := Fin.val_add_one_of_lt' forward
    by_cases low : i.val<k
    · rw [turn_low k hk i (by omega),turn_low k hk (i+1) (by omega)]
      convert path i.val forward using 1
      apply congrArg f
      exact Fin.ext step
    · by_cases edge : i.val=k
      · rw [turn_low k hk i edge.le]
        have end_ : turn k hk (i+1)=⟨m-1,by omega⟩ := by
          apply Fin.ext
          rw [turn_high k hk (i+1) (by omega),step,edge]
          dsimp
          omega
        rw [end_]
        convert symmetric last using 1
        exact congrArg f (Fin.ext edge)
      · have up : k < i.val := by omega
        have one : (turn k hk i).val=m+k-i.val := turn_high k hk i up
        have two : (turn k hk (i+1)).val=m+k-(i.val+1) := by
          rw [turn_high k hk (i+1) (by omega),step]
        have h := symmetric (path (m+k-(i.val+1)) (by omega))
        convert h using 1 <;> apply congrArg f <;> apply Fin.ext <;> dsimp <;> omega
  · have lastIndex : i.val=m-1 := by omega
    have zero : (i+1).val=0 := by
      change (i.val + 1%m)%m=0
      have one : 1%m=1 := Nat.mod_eq_of_lt (by omega)
      rw [one,show i.val+1=m by omega,Nat.mod_self]
    have left : turn k hk i=⟨k+1,hk⟩ := by
      apply Fin.ext
      rw [turn_high k hk i (by omega)]
      dsimp
      omega
    have right : turn k hk (i+1)=⟨0,by omega⟩ := by
      rw [turn_low k hk (i+1) (by omega)]
      exact Fin.ext zero
    rw [left,right]
    exact symmetric first

#print axioms turn_twice
#print axioms close_path
end Paper7.PermissionDirac
