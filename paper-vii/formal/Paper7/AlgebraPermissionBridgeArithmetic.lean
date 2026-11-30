import Paper7.AlgebraPermissionBridgeWords
import Paper7.FinitePrecisionBinaryPanel

/-! Genuine finite-width Boolean gate programs for the multiplication at
a certified bridge and the entire factorial in a large endpoint block.
The common width suffices for the unmodded integer answer. -/
namespace Paper7.PermissionBridgeArithmetic
open Finset WordSimulation BinaryPanel PermissionBridgeWords

variable {I:Type} {B:ℕ}

def decode {B:ℕ}(word:Word B):ℕ:=(bitWord word).toNat

theorem read (n:ℕ)(room:n<2^B):decode (enc B n)=n:=by
  simp [decode,enc,bitWord_bits,BitVec.toNat_ofNat,Nat.mod_eq_of_lt room]

def factorial (B:ℕ):ℕ→Code I B
  | 0=>literal B 1
  | n+1=>bind .mul (literal B (n+1:ℕ)) (factorial B n)

theorem factorial_run (n:ℕ)(x:I→Bool):(factorial B n).run x=enc B n.factorial:=by
  induction n with
  | zero=>exact literal_run ..
  | succ n ih=>
    rw [factorial,Nat.factorial_succ,Nat.cast_mul]
    exact bind_run .mul _ _ _ (literal_run _ x) ih

theorem factorial_size (n:ℕ):(factorial (I:=I) B n).gates≤B+n*(B+gateBudget B):=by
  induction n with
  | zero=>simp [factorial,literal_cost]
  | succ n ih=>
    have step:=bind_cost .mul (literal (I:=I) B (n+1:ℕ)) (factorial B n)
    rw [literal_cost] at step;rw [factorial,Nat.succ_mul];omega

theorem exact_factorial (m n:ℕ)(sub:m≤n)(x:I→Bool):decode ((factorial (width n) m).run x)=m.factorial:=by
  rw [factorial_run];exact read _ (fits sub (le_refl _))

theorem join {n l r:ℕ} (p q:Code I (width n)) (input:I→Bool)
    (lp:p.run input=enc _ l)(rq:q.run input=enc _ r)(fits_:l*r≤n.factorial):
    decode ((bind .mul p q).run input)=l*r ∧
    (bind .mul p q).gates≤p.gates+q.gates+30*(width n+1)^2:=by
  have code: (bind .mul p q).run input=enc _ (l*r:ℕ):=by
    rw [Nat.cast_mul];exact bind_run .mul p q input lp rq
  exact ⟨code ▸ read _ (fits (le_refl n) fits_),bind_cost ..⟩

#print axioms factorial_run
#print axioms factorial_size
#print axioms exact_factorial
#print axioms join
end Paper7.PermissionBridgeArithmetic
