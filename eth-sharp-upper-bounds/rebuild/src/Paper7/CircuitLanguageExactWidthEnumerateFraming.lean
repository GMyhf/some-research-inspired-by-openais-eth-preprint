import Paper7.CircuitLanguageExactWidthNamedRecords
import Paper7.CircuitOracleWitnessAddressRead
import Paper7.CircuitLanguageScratchFiles

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
open Relativized WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree CompactOutput QuerySegments

def twice_ (i : Term k):=i.times (.constant 2)
def equal_ (a b : Term k):Formula k:=.branch a b (.fixed true) (.fixed false)
def halfTest (p i : Term k):Formula k:=Formula.binary (· || ·) (equal_ p (twice_ i)) (equal_ p ((twice_ i).plus (.constant 1)))
theorem half_test (p i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (halfTest p i).value v m=true↔i.eval v=p.eval v/2:=by
  simp only [halfTest,Formula.binary_value,Bool.or_eq_true,equal_,UniformTableau.branch_value,twice_,Term.times_value,
    Term.plus,Term.eval,Bin.eval]
  change ((if p.eval v=i.eval v*2 then true else false)=true ∨ (if p.eval v=i.eval v*2+1 then true else false)=true)↔_
  split <;>split <;>simp_all <;>omega

def framed (n j : Term k) (digit : Formula (k+1)):Slot k:=
  WitnessRows.before j (twice_ n) (ExactWidth.Named.chosen n (halfTest j.up (last k))
    (always (.branch j.up (twice_ (last k)) (.fixed true) digit)))
    (CompactOutput.branch j (twice_ n) (always (.fixed false)) skip)

theorem actual_pair (xs : Word) (i : ℕ) (hi:i<xs.length):
    (Scratch.Map.record xs)[i*2]?=some true ∧ (Scratch.Map.record xs)[i*2+1]?=some xs[i]:=by
  have pos:=Scratch.Map.pairs_size xs
  have get (j : ℕ) (bound:j<2):(Scratch.Map.record xs)[i*2+j]?=([true,xs[i]]:Word)[j]?:=by
    rw [Scratch.Map.record,List.getElem?_append_left (by omega)]
    exact WitnessShape.flat_at xs (fun b=>[true,b]) 2 (fun _ _=>rfl) i j hi bound
  exact ⟨get 0 (by decide),get 1 (by decide)⟩

theorem framed_value (n j : Term k) (d : Formula (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool) (xs : Word)
    (size_:n.eval v=xs.length) (digits_:∀i,∀h:i<xs.length,d.value (extend v i) m=xs[i]):
    (framed n j d).see v m=(Scratch.Map.record xs)[j.eval v]?:=by
  have twice:(twice_ n).eval v=xs.length*2:=by simp only [twice_,Term.times_value,Term.eval,size_]
  rw [framed,WitnessRows.before_value,twice]
  by_cases inside:j.eval v<xs.length*2
  · rw [if_pos inside]
    let i:=j.eval v/2
    have small:i<xs.length:=by unfold i;omega
    have pick_ (q : ℕ) (_:q≤n.eval v):(halfTest j.up (last k)).value (extend v q) m=true↔q=i:=by
      rw [half_test,Term.lifted,last_at]
    rw [ExactWidth.Named.unique_choice n _ _ v m i (by omega) pick_,see_always,UniformTableau.branch_value,Term.lifted]
    have q:(twice_ (last k)).eval (extend v i)=i*2:=by simp only [twice_,Term.times_value,Term.eval,last_at]
    rw [q]
    obtain ⟨even_,odd_⟩:=actual_pair xs i small
    by_cases even:j.eval v=i*2
    · rw [if_pos even,even];exact even_.symm
    · have odd:j.eval v=i*2+1:=by unfold i at *;omega
      rw [if_neg even,digits_ i small,odd];exact odd_.symm
  · rw [if_neg inside,see_branch,twice]
    have count: (Scratch.Map.pairs xs).length=xs.length*2:=(Scratch.Map.pairs_size xs).trans (Nat.mul_comm ..)
    by_cases endpoint:j.eval v=xs.length*2
    · rw [if_pos endpoint,see_always,Scratch.Map.record,List.getElem?_append_right (by omega),endpoint,count,Nat.sub_self];rfl
    · have over:(Scratch.Map.record xs).length≤j.eval v:=by simp only [Scratch.Map.record,List.length_append,List.length_singleton,count];omega
      rw [if_neg endpoint,see_skip,List.getElem?_eq_none over]

end Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.Exhaust.framed_value

