import Paper7.AlgebraPermissionUniversalAux

/-! Contract the actual chain of ordinary two-port equality rows.
Its two terminal spins stay free while every internal spin is summed. -/
namespace Paper7.PermissionUniversalChain
open Finset PermissionUniversalAux
open scoped Classical BigOperators
variable {R:Type} [CommRing R] (Q:Matrix Bool Bool R)

def path:(n:ℕ)→Bool→(Fin n→Bool)→Bool→R
  | 0,x,_,y=>Q x y
  | n+1,x,z,y=>Q x (z 0)*path n (z 0) (Fin.tail z) y

theorem segments (n:ℕ) (x:Bool) (z:Fin n→Bool) (y:Bool):
    path Q n x z y=∏j:Fin (n+1),Q (Fin.cons (α:=fun _:Fin (n+1)=>Bool) x z j) (Fin.snoc (α:=fun _:Fin (n+1)=>Bool) z y j):=by
  induction n generalizing x with
  | zero=>simp [path,Fin.snoc_zero]
  | succ n ih=>
    have split:z=Fin.cons (z 0) (Fin.tail z):=(Fin.cons_self_tail z).symm
    rw [path,Fin.prod_univ_succ,ih]
    conv_rhs=>arg 1;rw [split,←Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]
    congr 1
    apply prod_congr rfl;intro i _
    congr 1
    · exact congrFun split.symm i
    · conv_rhs=>rw [split,←Fin.cons_snoc_eq_snoc_cons,Fin.cons_succ]

theorem transfer (n:ℕ) (x y:Bool):(∑z:Fin n→Bool,path Q n x z y)=(Q^(n+1)) x y:=by
  induction n generalizing x with
  | zero=>simp [path]
  | succ n ih=>
    rw [←(Fin.consEquiv (fun _:Fin (n+1)=>Bool)).sum_comp,Fintype.sum_prod_type,pow_succ',Matrix.mul_apply]
    apply sum_congr rfl;intro j _
    rw [←ih j,mul_sum];apply sum_congr rfl;intro z _
    change Q x (Fin.cons (α:=fun _:Fin (n+1)=>Bool) j z 0)*path Q n (Fin.cons (α:=fun _:Fin (n+1)=>Bool) j z 0) (Fin.tail (Fin.cons (α:=fun _:Fin (n+1)=>Bool) j z)) y=_
    simp

def pair (c:ℕ):Fin c×Bool≃Fin (2*c) where
  toFun q:=⟨2*q.1.val+q.2.toNat,by have:=q.1.isLt;cases q.2 <;> simp_all;omega⟩
  invFun i:=(⟨i.val/2,by have:=i.isLt;omega⟩,literal i)
  left_inv q:=by rcases q with ⟨i,s⟩;cases s <;> apply Prod.ext <;> first | apply Fin.ext;dsimp;omega | simp [literal,Nat.add_mod]
  right_inv i:=by
    apply Fin.ext
    change 2*(i.val/2)+(literal i).toNat=i.val
    have h:=Nat.mod_add_div i.val 2;have lim:=Nat.mod_lt i.val (by decide : 0<2)
    unfold literal;by_cases e:i.val%2=1 <;> simp [e] <;> omega

theorem parity (j:Fin c) (s:Bool):literal (pair c (j,s))=s:=congrArg Prod.snd ((pair c).symm_apply_apply (j,s))

#print axioms segments
#print axioms transfer
#print axioms pair
end Paper7.PermissionUniversalChain
