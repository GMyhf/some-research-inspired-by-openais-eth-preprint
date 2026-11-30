import Paper7.AlgebraPermissionReceiverSharp

/-! The parity precision count is exact for every finite rectangular box.
A retained node is precisely a choice of zero or one in each normalized
coordinate, so its physical representative is below the next dyadic modulus. -/
namespace Paper7.ReceiverParity
open Finset FinitePrecision ReceiverCells
variable {I:Type} [Fintype I] [DecidableEq I] {side:I→ℕ} {u:ℕ}

omit [DecidableEq I] in
theorem retained_one {b:I→ℕ} (k:ClosedBox b):retained 1 k ↔ ∀i,(k i).val<2:=by
  constructor
  · intro h i
    by_contra! q
    apply h
    exact (by decide : 2^1 ∣ 2).trans ((Nat.dvd_factorial (by decide) q).trans (dvd_prod_of_mem (fun i:I=>(k i).val.factorial) (mem_univ i)))
  · intro h
    have eq_ (i:I):(k i).val.factorial=1:=by
      have s:=h i; have e:(k i).val=0 ∨ (k i).val=1:=by omega
      rcases e with e|e <;> simp [e]
    simp [retained,factorialWeight,eq_]

abbrev Sig (side:I→ℕ) (u:ℕ):=Box (fun i=>min (side i) (2^(u+1)))

def signature (u:ℕ) (x:Box side):Sig side u:=cell (u+1) x

def unclip (z:Sig side u):Box side:=fun i=>⟨(z i).val,(z i).isLt.trans_le (min_le_left ..)⟩

def encode (m:Feature side u 1):Sig side u:=fun i=>⟨(point m.1 m.2.val i).val,by
  apply lt_min (point m.1 m.2.val i).isLt
  have small:= (m.1 i).isLt.trans_le (min_le_right ..)
  have low:=(retained_one m.2.val).mp m.2.property i
  have two:(m.2.val i).val=0 ∨ (m.2.val i).val=1:=by omega
  change (m.1 i).val+2^u*(m.2.val i).val<2^(u+1)
  rcases two with e|e <;> rw [e,pow_succ] <;> omega⟩

omit [DecidableEq I] in
theorem encode_injective:Function.Injective (encode (side:=side) (u:=u)):=by
  rintro ⟨r,⟨k,hk⟩⟩ ⟨s,⟨l,hl⟩⟩ eq_
  have hp:point r k=point s l:=by
    funext i;exact Fin.ext (congrArg (fun z:Fin (min (side i) (2^(u+1)))=>z.val) (congrFun eq_ i))
  have cells:=congrArg (cell u) hp
  simp only [row] at cells;subst s
  have kr:k=l:=by
    funext i;apply Fin.ext
    rw [←normalized r k i,hp,normalized]
  subst l;rfl

omit [DecidableEq I] in
theorem encode_onto:Function.Surjective (encode (side:=side) (u:=u)):=by
  intro z
  let x:=unclip z
  have legal:retained 1 (normalize u x):=by
    apply (retained_one _).mpr;intro i
    change (z i).val/2^u<2
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    have small:=(z i).isLt.trans_le (min_le_right ..)
    simpa only [pow_succ,mul_comm] using small
  refine ⟨⟨cell u x,⟨normalize u x,legal⟩⟩,?_⟩
  funext i;apply Fin.ext;exact congrArg (fun v:Box side=>(v i).val) (gather u x)

noncomputable def equiv (side:I→ℕ) (u:ℕ):Feature side u 1 ≃ Sig side u:=
  Equiv.ofBijective encode ⟨encode_injective,encode_onto⟩

theorem bits (w:I→ℕ) (u:ℕ):Fintype.card (Feature (fun i=>2^(w i)) u 1)=2^(∑i,min (w i) (u+1)):=by
  rw [Fintype.card_congr (equiv (fun i=>2^(w i)) u),Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [←Finset.prod_pow_eq_pow_sum]
  apply prod_congr rfl;intro i _
  rcases le_total (w i) (u+1) with h|h
  · simp [Nat.min_eq_left h,Nat.min_eq_left (Nat.pow_le_pow_right (by decide:0<2) h)]
  · simp [Nat.min_eq_right h,Nat.min_eq_right (Nat.pow_le_pow_right (by decide:0<2) h)]

#print axioms retained_one
#print axioms encode_onto
#print axioms bits
end Paper7.ReceiverParity
