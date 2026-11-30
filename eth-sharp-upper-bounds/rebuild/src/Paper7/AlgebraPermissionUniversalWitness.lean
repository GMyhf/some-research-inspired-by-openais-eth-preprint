import Paper7.FinitePrecisionSelectedRecurrence
import Paper7.FiniteThreshold

/-! A single ordinary count of physical-spin witnesses with a fixed
p-bit comparison block gives the full scalar of the actual zero-mode
child, modulo its nominal precision. -/
namespace Paper7.PermissionUniversalWitness
open Finset NativeNetwork FinitePrecision FiniteThreshold
open scoped Classical BigOperators
variable {X:Type} [Fintype X] {p:ℕ}

abbrev Witness (f:X→Word p):=(x:X)×{b:Fin p→Bool // number b<(f x).val}

theorem counts (f:X→Word p):((Nat.card (Witness f):ℕ):Word p)=∑x,f x:=by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum]
  apply sum_congr rfl;intro x _
  rw [←Nat.card_eq_fintype_card,threshold_count _ _ (f x).val_lt.le,ZMod.natCast_zmod_val]

noncomputable def term (G:Net (Word p)) (x:G.E→Bool):Word p:=
  (∏v,G.lval v x)*∏w,G.rval w x

theorem network (G:Net (Word p)):((Nat.card (Witness (term G)):ℕ):Word p)=contraction G:=counts (term G)

theorem digit (b:Fin p→Bool) (i:Fin p):b i=(number b).testBit (p-1-i.val):=by
  induction p with
  | zero=>exact Fin.elim0 i
  | succ p ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · have tail:=number_lt (fun j:Fin p=>b j.succ)
      change b 0=(number b).testBit (p+1-1-0)
      simp only [Nat.add_sub_cancel,Nat.sub_zero,number]
      cases b 0 <;> simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow tail]
    · have low:p+1-1-j.succ.val=p-1-j.val:=by have:=j.isLt;change p+1-1-(j.val+1)=_;omega
      have lt:p-1-j.val<p:=by have:=j.isLt;omega
      rw [low,number]
      cases b 0 <;> simp [Nat.testBit_two_pow_add_gt lt,ih (fun j=>b j.succ) j]

theorem access (G:Net (Word p)):∃b:Fin p→Bool, (∀i,b i=((contraction G).val.testBit (p-1-i.val))) ∧
    (wordEquiv p b).val=(contraction G).val:=by
  let z:=contraction G
  let b:Fin p→Bool:=(wordEquiv p).symm ⟨z.val,z.val_lt⟩
  refine ⟨b,?_,congrArg Fin.val ((wordEquiv p).apply_symm_apply ⟨z.val,z.val_lt⟩)⟩
  intro i
  have target: number b=z.val:=congrArg Fin.val ((wordEquiv p).apply_symm_apply ⟨z.val,z.val_lt⟩)
  rw [←target]
  exact digit b i

#print axioms counts
#print axioms network
#print axioms access
end Paper7.PermissionUniversalWitness
