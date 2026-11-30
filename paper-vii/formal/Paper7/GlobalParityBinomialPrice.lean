import Paper7.GlobalParityZeroPath
import Mathlib.Data.Fintype.Powerset

/-! Every ordered r-tuple lies in an r-subset of an M-point universe.
Counting tuples yields the exact rational factor (M/r)^r in the
single-read adaptive lower bound, with no integrality rounding loss. -/
noncomputable section
namespace Paper7.GlobalParityBinomialPrice
open Finset GlobalParityZeroPath
open scoped BigOperators Classical
abbrev Boxes (M r:ℕ):=↥((univ:Finset (Fin M)).powersetCard r)
def pack {M r:ℕ} (within:r≤M) (v:Fin r→Fin M):∃S:Boxes M r,∀i,v i∈S.val:=by
  let e:Finset (Fin M):=univ.image v
  have cap:e.card≤r:=by simpa only [card_univ,Fintype.card_fin] using card_image_le (s:=univ) (f:=v)
  obtain ⟨s,have_,subset,eq⟩:=exists_subsuperset_card_eq (subset_univ e) cap (by simpa using within)
  exact ⟨⟨s,mem_powersetCard.mpr ⟨subset,eq⟩⟩,fun i=>have_ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩
theorem choose_bound {M r:ℕ} (within:r≤M):M^r≤M.choose r*r^r:=by
  let R (v:Fin r→Fin M):Boxes M r:=(pack within v).choose
  let f:(Fin r→Fin M)→((S:Boxes M r)×(Fin r→↥S.val)):=fun v=>⟨R v,fun i=>⟨v i,(pack within v).choose_spec i⟩⟩
  let restore:((S:Boxes M r)×(Fin r→↥S.val))→(Fin r→Fin M):=fun v i=>(v.2 i).val
  have left:Function.LeftInverse restore f:=fun _=>rfl
  have bound:=Fintype.card_le_of_injective f left.injective
  have c (s:Boxes M r):Fintype.card ↥s.val=r:=(Fintype.card_coe _).trans (mem_powersetCard.mp s.property).2
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_sigma,c,Finset.sum_const,card_univ,nsmul_eq_mul,
    Boxes,Fintype.card_coe,card_powersetCard] using bound
theorem rational {M r:ℕ} (pos:0<r) (within:r≤M):(M/(r:ℚ))^r≤M.choose r:=by
  rw [div_pow,div_le_iff₀ (pow_pos (by exact_mod_cast pos) _)]
  exact_mod_cast choose_bound within
theorem contribution (M r:ℕ):M.choose r≤mass M r:=by
  let i:Fin (r+1):=⟨r,by omega⟩
  exact single_le_sum (f:=fun j:Fin (r+1)=>M.choose j.val) (fun _ _=>Nat.zero_le _) (mem_univ i)
theorem guaranteed (n t k:ℕ) (T:GlobalParityZeroPath.Tree (Fin (2^n))) (correct:Correct T t)
    (small:t/2≤2^k) (within:t≤2^n):
    (n-k)*(t/2)≤T.path.length:=by
  let r:=t/2;let L:=T.path.length
  have hard:=lower T t correct;rw [Fintype.card_fin] at hard
  have c:(2^n).choose r≤2^L:=(contribution _ _).trans hard
  have box: (2^n)^r≤(2^n).choose r*r^r:=choose_bound (by dsimp only [r];omega)
  have hi:(2^n)^r≤2^L*(2^k)^r:=box.trans (Nat.mul_le_mul c (Nat.pow_le_pow_left small r))
  rw [←pow_mul,←pow_mul,←pow_add] at hi
  have exp:= (Nat.pow_le_pow_iff_right (by decide:1<2)).mp hi
  change (n-k)*r≤L;rw [Nat.sub_mul];omega
#print axioms rational
#print axioms guaranteed
end Paper7.GlobalParityBinomialPrice
end
