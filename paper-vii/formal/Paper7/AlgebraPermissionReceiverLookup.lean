import Paper7.AlgebraPermissionReceiverParity

/-! Every function of the jointly surviving signatures is an actual
staged parity receiver. Side-specific columns may select these functions
independently. -/
namespace Paper7.ReceiverLookup
open Finset FinitePrecision ReceiverCells ReceiverParity
variable {I:Type} [Fintype I] [DecidableEq I] {side:I→ℕ}

theorem split_mod (a b u:ℕ):
    a%2^(u+1)=b%2^(u+1) ↔ a%2^u=b%2^u ∧ a/2^u%2=b/2^u%2:=by
  rw [pow_succ]
  constructor
  · intro h
    exact ⟨(Nat.mod_mul_right_mod a (2^u) 2).symm.trans ((congrArg (·%2^u) h).trans (Nat.mod_mul_right_mod b (2^u) 2)),
      (Nat.mod_mul_right_div_self a (2^u) 2).symm.trans ((congrArg (·/2^u) h).trans (Nat.mod_mul_right_div_self b (2^u) 2))⟩
  · rintro ⟨l,r⟩;rw [Nat.mod_mul,Nat.mod_mul,l,r]

theorem cast_bit (n:ℕ):(n:Word 1)=(if n%2=1 then 1 else 0):=by
  have red:(n:Word 1)=((n%2:ℕ):Word 1):=by exact (ZMod.natCast_mod n 2).symm
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [red,h]

omit [Fintype I] [DecidableEq I] in
theorem coordinate (L:List ℕ) (i:I) (z:ℕ):Staged side L 1
    (fun x=>if (x i).val%2^(depthOfSchedule L+1)=z%2^(depthOfSchedule L+1) then 1 else 0):=by
  let u:=depthOfSchedule L
  have hlow:Staged side L 1 (fun x=>if (x i).val%2^u=z%2^u then 1 else 0):=by
    have h:=((schedule_coordinates (side:=side) L i).2 (z:ℤ)) 1
    convert h using 1
    funext x
    have law: (((x i).val:ℤ)≡(z:ℤ) [ZMOD (2:ℤ)^u]) ↔ (x i).val%2^u=z%2^u:=by
      simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.ModEq] using
        (Int.natCast_modEq_iff (a:=(x i).val) (b:=z) (n:=2^u))
    simp only [u] at law ⊢
    simp [law]
  have hq:Staged side L 1 (fun x=>(((((x i).val/2^u):ℕ)):Word 1)):=by
    have h:=(schedule_coordinates (side:=side) L i).1 1
    convert h using 1
    funext x;norm_cast
  have hhigh:Staged side L 1 (fun x=>if (x i).val/2^u%2=z/2^u%2 then 1 else 0):=by
    rcases Nat.mod_two_eq_zero_or_one (z/2^u) with eq_|eq_
    · have sub_:=Staged.sub (Staged.constant (side:=side) L 1 1) hq
      convert sub_ using 1
      funext x
      have bit_:=Nat.mod_two_eq_zero_or_one ((x i).val/2^u)
      rcases bit_ with b|b <;> simp [cast_bit,eq_,b]
    · convert hq using 1;funext x;simp [cast_bit,eq_]
  convert hlow.mul hhigh using 1
  funext x
  simp only [split_mod,u];split_ifs <;> simp_all

omit [Fintype I] [DecidableEq I] in
private theorem joint {T:Type} (A:Finset T) (L:List ℕ) (f:T→Box side→Word 1)
    (h:∀j,Staged side L 1 (f j)):Staged side L 1 (fun x=>∏j∈A,f j x):=by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using Staged.constant (side:=side) L 1 1
  | insert a A ha ih => simpa [prod_insert,ha] using (h a).mul ih

omit [Fintype I] [DecidableEq I] in
private theorem total {T:Type} (A:Finset T) (L:List ℕ) (f:T→Box side→Word 1)
    (h:∀j,Staged side L 1 (f j)):Staged side L 1 (fun x=>∑j∈A,f j x):=by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using Staged.constant (side:=side) L 1 0
  | insert a A ha ih => simpa [sum_insert,ha] using (h a).add ih

omit [DecidableEq I] in
theorem flag (L:List ℕ) (z:Sig side (depthOfSchedule L)):Staged side L 1
    (fun x=>if signature (depthOfSchedule L) x=z then 1 else 0):=by
  classical
  let f (i:I) (x:Box side):Word 1:=if (x i).val%2^(depthOfSchedule L+1)=(z i).val%2^(depthOfSchedule L+1) then 1 else 0
  have g:=joint univ L f (fun i=>coordinate L i (z i).val)
  convert g using 1;funext x
  have same (i:I):(x i).val%2^(depthOfSchedule L+1)=(z i).val%2^(depthOfSchedule L+1) ↔ signature (depthOfSchedule L) x i=z i:=by
    rw [←Fin.val_inj,Nat.mod_eq_of_lt ((z i).isLt.trans_le (min_le_right ..))]
    rfl
  simp only [f,same,Finset.prod_boole]
  simp [funext_iff]

theorem arbitrary (L:List ℕ) (g:Sig side (depthOfSchedule L)→Word 1):
    Staged side L 1 (fun x=>g (signature (depthOfSchedule L) x)):=by
  classical
  let u:=depthOfSchedule L
  let f (z:Sig side u) (x:Box side):Word 1:=(if signature u x=z then 1 else 0)*g z
  have h (z:Sig side u):Staged side L 1 (f z):=by
    have c:=Staged.constant (side:=side) L 1 ((g z).val:ℤ)
    simpa [f,u] using (flag L z).mul c
  have all_:=total univ L f h
  convert all_ using 1;funext x
  simp [f,ite_mul,u]

#print axioms coordinate
#print axioms flag
#print axioms arbitrary
end Paper7.ReceiverLookup
