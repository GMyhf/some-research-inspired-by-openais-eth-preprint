import Paper7.NormalBarrierMinimaxProtocol
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic

/-! A finite binary table block read through one complete extension-field
element. Kernel and range are computed from the actual weighted sum map.
The uniform nonzero table loses a fraction at least 2^(-e-1) whenever
the block has at least e+1 truth-table entries. -/

namespace Paper7.NormalBarrier.FieldProbe
open scoped BigOperators
variable {I K G:Type*} [Fintype I] [DecidableEq I] [Fintype K] [Field K] [DecidableEq K] [CharP K 2]

def embed : ZMod 2→+*K := ZMod.castHom (dvd_refl 2) K

def linearRead (g:I→K) : (I→ZMod 2)→+K where
  toFun a := ∑i,embed (a i)*g i
  map_zero' := by simp
  map_add' a b := by simp [add_mul,Finset.sum_add_distrib]

noncomputable def kernelRows (g:I→K) := Finset.univ.filter (fun a:I→ZMod 2 => linearRead g a=0)
def inputs (I:Type*) [Fintype I] [DecidableEq I] := (Finset.univ:Finset (I→ZMod 2)).erase 0

theorem kernel_size (g:I→K) (e:ℕ) (fieldSize:Fintype.card K=2^e) (ed:e≤Fintype.card I) :
    2^(Fintype.card I-e)≤(kernelRows g).card := by
  classical
  let f := linearRead g
  have eq := f.ker.card_mul_index
  rw [AddSubgroup.index_ker] at eq
  have kr : Nat.card f.ker=(kernelRows g).card := by
    calc
      Nat.card f.ker=Nat.card (kernelRows g) := Nat.card_congr (Equiv.subtypeEquivRight (fun x => by simp [f,kernelRows]))
      _ = _ := by simp [Nat.card_eq_fintype_card]
  have rang : Nat.card f.range≤Fintype.card K := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have dim : Nat.card (I→ZMod 2)=2^Fintype.card I := by simp [Nat.card_eq_fintype_card]
  rw [kr,dim] at eq
  have h := eq.symm.le.trans (Nat.mul_le_mul_left _ (rang.trans_eq fieldSize))
  have exponent : 2^(Fintype.card I-e)*2^e=2^Fintype.card I := by rw [←pow_add,Nat.sub_add_cancel ed]
  exact Nat.le_of_mul_le_mul_right (exponent.le.trans h) (by positivity)

theorem input_card : (inputs I).card=2^Fintype.card I-1 := by simp [inputs]

def marked (g:I→K) (a:inputs I) : ℕ := if linearRead g a.val≠0 then 1 else 0

omit [Fintype K] in
theorem nonzero_tally (g:I→K) :
    (∑a:inputs I,marked g a)+(kernelRows g).card=2^Fintype.card I := by
  classical
  have h : (∑a:inputs I,marked g a)=∑a:I→ZMod 2,if linearRead g a≠0 then 1 else 0 := by
    rw [show (∑a:inputs I,marked g a)=∑a∈inputs I,if linearRead g a≠0 then 1 else 0 by
      exact Finset.sum_coe_sort _ (fun a => if linearRead g a≠0 then 1 else 0)]
    rw [←Finset.sum_erase_add (Finset.univ:Finset (I→ZMod 2)) (fun a => if linearRead g a≠0 then 1 else 0) (Finset.mem_univ 0)]
    simp [inputs]
  rw [h]
  have p := Finset.sum_filter_add_sum_filter_not (Finset.univ:Finset (I→ZMod 2)) (fun a => linearRead g a=0) (fun _ => (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,Finset.card_univ,Fintype.card_fun,ZMod.card] at p
  rw [Nat.add_comm]
  simpa only [kernelRows,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using p

theorem block_price (g:I→K) (e:ℕ) (fieldSize:Fintype.card K=2^e) (room:e<Fintype.card I) :
    (∑a:inputs I,(marked g a:ℝ))≤(1-((2:ℝ)^(e+1))⁻¹)*Fintype.card (inputs I) := by
  let n := Fintype.card I
  let A := (∑a:inputs I,marked g a)
  let T := (2:ℝ)^n
  let q := (2:ℝ)^e
  let B := (2:ℝ)^(n-e)
  have b2 : 2≤B := by dsimp [B]; exact_mod_cast (show 2≤2^(n-e) by
    convert Nat.pow_le_pow_right (by decide : 0<2) (show 1≤n-e by change e<n at room; omega) using 1)
  have qpos : 0<q := by dsimp [q]; positivity
  have Tpos : 1≤2^n := Nat.one_le_pow _ _ (by decide)
  have rep : B*q=T := by dsimp [B,T,q]; rw [←pow_add,Nat.sub_add_cancel (show e≤n from room.le)]
  have account : (A:ℝ)+B≤T := by
    have k := kernel_size g e fieldSize room.le
    dsimp only [B,T,n]
    exact_mod_cast (Nat.add_le_add_left k A).trans_eq (nonzero_tally g)
  have card : (Fintype.card (inputs I):ℝ)=T-1 := by
    rw [Fintype.card_coe,input_card,Nat.cast_sub Tpos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  rw [card,pow_succ,←Nat.cast_sum]
  change (A:ℝ)≤(1-(q*2)⁻¹)*(T-1)
  have bb := mul_le_mul_of_nonneg_right account (by positivity : 0≤q*2)
  have b := mul_le_mul_of_nonneg_right b2 qpos.le
  have den : q*2≠0 := by positivity
  field_simp
  nlinarith only [bb,rep,b]

end Paper7.NormalBarrier.FieldProbe

#print axioms Paper7.NormalBarrier.FieldProbe.kernel_size
#print axioms Paper7.NormalBarrier.FieldProbe.block_price
