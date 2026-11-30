import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Finset.Sort
import Paper7.FiniteThreshold

/-! The single exposed jth digit is the parity of the number of
strictly increasing lists of 2^j accepting fixed-width certificates.
Every accepting list has exactly (2^j)*w raw witness bits. -/

namespace Paper7.ExposedDigit

open Finset
attribute [local instance] Classical.propDecidable

theorem choose_bit (N j:ℕ) : (N.choose (2^j))%2=if N.testBit j then 1 else 0 := by
  induction j generalizing N with
  | zero=>
    rw [pow_zero,Nat.choose_one_right]
    cases h:N.testBit 0
    · have ne:N%2≠1:=fun q=>by rw [Nat.mod_two_eq_one_iff_testBit_zero.mp q] at h;contradiction
      simp only [Bool.false_eq_true,if_false];omega
    · exact Nat.mod_two_eq_one_iff_testBit_zero.mpr h
  | succ j ih=>
    have q:=Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=N) (k:=2^(j+1))
    rw [pow_succ,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide),Nat.choose_zero_right,one_mul] at q
    rw [Nat.testBit_succ,←ih (N/2),pow_succ]
    exact q

variable {w n:ℕ}
abbrev Raw (n w:ℕ):=Fin n→Fin w→Bool

def index (x:Fin w→Bool) : Fin (2^w) := ⟨FiniteThreshold.number x,FiniteThreshold.number_lt x⟩

def bitWord (w:ℕ) : (Fin w→Bool) ≃ Fin (2^w) where
  toFun:=index
  invFun q:=FiniteThreshold.digits w q.val
  left_inv x:=FiniteThreshold.number_injective w (FiniteThreshold.number_digits _ _ (FiniteThreshold.number_lt x))
  right_inv q:=Fin.ext (FiniteThreshold.number_digits _ _ q.isLt)

variable (accept:Fin (2^w)→Bool)

def pass (x:Raw n w) := StrictMono (fun i=>index (x i)) ∧ ∀i,accept (index (x i))=true

def pool := Finset.univ.filter (fun u=>accept u=true)

noncomputable def increasing (n:ℕ) : {x:Raw n w // pass accept x} ≃ ↥((pool accept).powersetCard n) where
  toFun x:=⟨univ.image (fun i=>index (x.val i)),Finset.mem_powersetCard.mpr ⟨by
    intro z hz;obtain ⟨i,_,rfl⟩:=mem_image.mp hz;simp [pool,x.property.2 i],
    by rw [Finset.card_image_of_injective _ x.property.1.injective,card_univ,Fintype.card_fin]⟩⟩
  invFun v:=let h:=Finset.mem_powersetCard.mp v.property
            let f:=v.val.orderEmbOfFin h.2
            ⟨fun i=>(bitWord w).symm (f i),by
              have equal (i):index ((bitWord w).symm (f i))=f i:=(bitWord w).apply_symm_apply _
              constructor
              · intro i j lt;change index ((bitWord w).symm (f i)) < index ((bitWord w).symm (f j));rw [equal,equal];exact f.strictMono lt
              · intro i;rw [equal];exact (mem_filter.mp (h.1 (v.val.orderEmbOfFin_mem h.2 i))).2⟩
  left_inv x:=by
    apply Subtype.ext;funext i;apply (bitWord w).injective
    let image:=univ.image (fun j=>index (x.val j))
    have hc:image.card=n:=by rw [Finset.card_image_of_injective _ x.property.1.injective,card_univ,Fintype.card_fin]
    have same:(fun j=>index (x.val j))=image.orderEmbOfFin hc:=
      orderEmbOfFin_unique hc (fun j=>mem_image_of_mem _ (mem_univ j)) x.property.1
    exact ((bitWord w).apply_symm_apply _).trans (congrFun same i).symm
  right_inv v:=by
    apply Subtype.ext
    let e:=v.val.orderEmbOfFin (Finset.mem_powersetCard.mp v.property).2
    have equal (i:Fin n):index ((bitWord w).symm (e i))=e i:=(bitWord w).apply_symm_apply _
    change univ.image (fun i=>index ((bitWord w).symm (e i)))=v.val
    simp_rw [equal];exact image_orderEmbOfFin_univ ..

theorem accepted_lists (j:ℕ) :
    Nat.card {x:Raw (2^j) w // pass accept x}%2=if (pool accept).card.testBit j then 1 else 0 := by
  rw [Nat.card_congr (increasing accept (2^j)),Nat.card_eq_fintype_card,Fintype.card_coe,card_powersetCard,choose_bit]

theorem witness_length {j a M:ℕ} (hj:j≤a) (cap:2^a≤M) : 2^j*w≤M*w :=
  Nat.mul_le_mul_right w ((Nat.pow_le_pow_right (by decide:0<2) hj).trans cap)

#print axioms accepted_lists
#print axioms witness_length

end Paper7.ExposedDigit
