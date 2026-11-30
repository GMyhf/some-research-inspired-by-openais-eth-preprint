import Paper7.CircuitOracleCompactPublicNumbers
import Init.Data.BitVec.Bitblast

namespace Paper7.CircuitLanguages.Relativized.CompactNumbers
open scoped Classical

/-- A carry is generated at some lower column and propagated through every intervening column. -/
def Carries (x y : ℕ→Bool) (k : ℕ):Prop:=
  ∃j<k,x j=true ∧ y j=true ∧ ∀h<k,j<h→x h=true ∨ y h=true
theorem next_carry (x y : ℕ→Bool) (k : ℕ):Carries x y (k+1)↔
    (x k=true ∧ y k=true) ∨ ((x k=true ∨ y k=true) ∧ Carries x y k):=by
  constructor
  · rintro ⟨j,hj,a,b,oth⟩
    by_cases eq:j=k
    · subst j;exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨oth k (Nat.lt_succ_self _) (by omega),j,by omega,a,b,fun h hk=>oth h (by omega)⟩
  · rintro (⟨a,b⟩|⟨top,j,hj,a,b,rest⟩)
    · exact ⟨k,Nat.lt_succ_self _,a,b,fun h hi hj=>by omega⟩
    · refine ⟨j,by omega,a,b,?_⟩
      intro h hi more
      by_cases eq:h=k
      · simpa only [eq] using top
      · exact rest h (by omega) more
theorem carry_iff (x y : BitVec B) (k : ℕ):BitVec.carry k x y false=true↔
    Carries x.getLsbD y.getLsbD k:=by
  induction k with
  | zero=>simp [Carries]
  | succ k ih=>
    rw [BitVec.carry_succ,next_carry,←ih]
    cases x.getLsbD k <;>cases y.getLsbD k <;>cases BitVec.carry k x y false <;>decide

theorem sum_bit (x y B k : ℕ) (hk:k<B):
    (x+y).testBit k=(x.testBit k ^^ (y.testBit k ^^ decide (Carries x.testBit y.testBit k))):=by
  classical
  let a:=BitVec.ofNat B x
  let b:=BitVec.ofNat B y
  have h:=BitVec.getLsbD_add hk a b
  have ax (j : ℕ) (hj:j<B):a.getLsbD j=x.testBit j:=by simp [a,BitVec.getLsbD,hj]
  have by_ (j : ℕ) (hj:j<B):b.getLsbD j=y.testBit j:=by simp [b,BitVec.getLsbD,hj]
  have sum:(a+b).getLsbD k=(x+y).testBit k:=by simp [a,b,BitVec.getLsbD,hk]
  have equiv:Carries a.getLsbD b.getLsbD k↔Carries x.testBit y.testBit k:=by
    constructor <;>rintro ⟨j,lt,p,q,r⟩
    · exact ⟨j,lt,(ax j (lt.trans hk)).symm.trans p,(by_ j (lt.trans hk)).symm.trans q,
        fun i hi hji=>by simpa only [ax i (hi.trans hk),by_ i (hi.trans hk)] using r i hi hji⟩
    · exact ⟨j,lt,(ax j (lt.trans hk)).trans p,(by_ j (lt.trans hk)).trans q,
        fun i hi hji=>by simpa only [ax i (hi.trans hk),by_ i (hi.trans hk)] using r i hi hji⟩
  have carry:BitVec.carry k a b false=decide (Carries x.testBit y.testBit k):=
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact (carry_iff a b k).trans equiv)
  simpa only [sum,ax k hk,by_ k hk,carry] using h

end Paper7.CircuitLanguages.Relativized.CompactNumbers
#print axioms Paper7.CircuitLanguages.Relativized.CompactNumbers.sum_bit


