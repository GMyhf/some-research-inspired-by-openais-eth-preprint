import Paper7.CircuitOracleCompactRankCompiled
import Mathlib.Logic.Equiv.Fin.Basic

namespace Paper7.CircuitBlocks.Boundary.Ordinal
open CircuitLanguages.Relativized.CompactRank

theorem bound (f : ℕ→Bool) (n : ℕ):count f n≤n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [count];cases f n <;>simp only [Bool.toNat_false,Bool.toNat_true] <;>omega
theorem monotone (f : ℕ→Bool):Monotone (count f):=by
  apply monotone_nat_of_le_succ;intro i;rw [count];omega
theorem strict_on (f : ℕ→Bool) {i j : ℕ} (earlier:i<j) (mark:f i=true):count f i<count f j:=by
  have step:count f (i+1)=count f i+1:=by rw [count,mark];rfl
  have inc:=monotone f earlier;change count f (i+1)≤count f j at inc;omega

theorem occurs (f : ℕ→Bool) (n : ℕ) (k : Fin (count f n)):
    ∃i:Fin n,f i.val=true ∧ count f i.val=k.val:=by
  induction n with
  | zero=>exact k.elim0
  | succ n ih=>
    have hk:=k.isLt
    by_cases less:k.val<count f n
    · obtain ⟨i,h,r⟩:=ih ⟨k.val,less⟩;exact ⟨i.castSucc,h,r⟩
    · change k.val<count f n+(f n).toNat at hk
      have mark:f n=true:=by cases h:f n <;>simp only [h,Bool.toNat_false,Bool.toNat_true,Nat.add_zero] at hk <;>simp_all
      refine ⟨Fin.last n,mark,?_⟩
      change count f n=k.val;rw [mark] at hk;change k.val<count f n+1 at hk;omega

def rank (f : ℕ→Bool) (n : ℕ) (i : {j:Fin n // f j.val=true}):Fin (count f n):=⟨count f i.val.val,strict_on f i.val.isLt i.property⟩

noncomputable def numbering (f : ℕ→Bool) (n : ℕ):{j:Fin n // f j.val=true}≃Fin (count f n):=
  Equiv.ofBijective (rank f n) (by
    constructor
    · intro i j eq
      have same:count f i.val.val=count f j.val.val:=congrArg Fin.val eq
      apply Subtype.ext;apply Fin.ext
      by_contra ne
      rcases Nat.lt_or_gt_of_ne ne with h|h
      · exact (Nat.ne_of_lt (strict_on f h i.property)) same
      · exact (Nat.ne_of_gt (strict_on f h j.property)) same
    · intro k;obtain ⟨i,a,h⟩:=occurs f n k;exact ⟨⟨i,a⟩,Fin.ext h⟩)

theorem number_value (f : ℕ→Bool) (n : ℕ) (i : {j:Fin n // f j.val=true}):(numbering f n i).val=count f i.val.val:=rfl

def linear (a : Fin r) (j : Fin b):Fin (r*b):=finProdFinEquiv (a,j)
theorem linear_value (a : Fin r) (j : Fin b):(linear a j).val=a.val*b+j.val:=by change j.val+b*a.val=_;ac_rfl
def flat (b : ℕ) (p : ℕ→ℕ→Bool) (i : ℕ):Bool:=p (i/b) (i%b)
theorem flat_cell (p : ℕ→ℕ→Bool) (a : ℕ) (j : Fin b):flat b p (a*b+j.val)=p a j.val:=by
  have pos:0<b:=(Nat.zero_le _).trans_lt j.isLt
  rw [flat,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt,Nat.add_comm (a*b) j.val,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt j.isLt,Nat.zero_add]

end Paper7.CircuitBlocks.Boundary.Ordinal
#print axioms Paper7.CircuitBlocks.Boundary.Ordinal.numbering

