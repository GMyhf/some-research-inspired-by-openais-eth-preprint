import Paper7.NativeCyclicWords
import Paper7.NativePublicWord

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem generator_power (n r k:ℕ):(generator n r)^k=Finsupp.single (k:ZMod r) (1:ZMod n):=by
  rw [generator,AddMonoidAlgebra.single_pow]
  simp only [nsmul_eq_mul,mul_one,one_pow]

theorem generator_zero (n r k:ℕ) (avoid:¬r∣k):((generator n r)^k) (0:ZMod r)=0:=by
  rw [generator_power]
  apply Finsupp.single_eq_of_ne
  exact Ne.symm (fun h=>avoid ((ZMod.natCast_eq_zero_iff k r).mp h))

theorem constant_coefficient (n r a i:ℕ) (small:a<n) (ir:i<r) (x:Cyclic n r) (zero:x 0=0):
    ((x+(a:Cyclic n r)) (i:ZMod r)).val=if i=0 then a else (x (i:ZMod r)).val:=by
  have zi:((0:ZMod r)=(i:ZMod r))↔i=0:=by
    rw [eq_comm,←Nat.cast_zero,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ir,Nat.zero_mod]
  change (x (i:ZMod r)+(Finsupp.single (0:ZMod r) (a:ZMod n)) (i:ZMod r)).val=_
  simp only [Finsupp.single_apply,zi]
  by_cases iz:i=0
  · rw [if_pos iz,iz,Nat.cast_zero,zero,zero_add,ZMod.val_natCast,Nat.mod_eq_of_lt small,if_pos rfl]
  · rw [if_neg iz,add_zero,if_neg iz]

theorem constant_added (w r value dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) [NeZero (r.eval v)] (x:Cyclic n (r.eval v))
    (positive:0<w.eval v) (small:value.eval v<n) (zero:x 0=0)
    (raw:Rep (w.eval v) (r.eval v) m (dst.eval v) x):
    let out:=rows 0 m ((NativePublicWord.fill w value dst (workT w r dst)).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      Rep (w.eval v) (r.eval v) out (dst.eval v) (x+(value.eval v:Cyclic n (r.eval v))):=by
  have cap:(workT w r dst).eval v=dst.eval v+w.eval v*r.eval v:=by
    simp only [workT,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have full:dst.eval v+w.eval v≤(workT w r dst).eval v:=by
    have bound:=Nat.mul_le_mul_left (w.eval v) (NeZero.pos (r.eval v))
    rw [Nat.mul_one] at bound
    rw [cap]
    omega
  have hit:=NativePublicWord.filled w value dst (workT w r dst) v m positive full
  refine ⟨fun i hi=>hit.1 i (by omega) (Or.inl hi),?_⟩
  intro i hi
  rw [constant_coefficient n _ _ i small hi x zero]
  by_cases iz:i=0
  · rw [if_pos iz,iz,Nat.mul_zero,Nat.add_zero]
    exact hit.2
  · rw [if_neg iz]
    apply Eq.trans ?_ (raw i hi)
    apply view_congr
    intro j hj
    have lower:dst.eval v+w.eval v≤dst.eval v+w.eval v*i:=by
      have h:=Nat.mul_le_mul_left (w.eval v) (show 1 ≤ i by omega)
      rw [Nat.mul_one] at h
      omega
    have upper:dst.eval v+w.eval v*i+w.eval v≤(workT w r dst).eval v:=by
      have h:=Nat.mul_le_mul_left (w.eval v) hi
      rw [Nat.mul_succ] at h
      rw [cap]
      omega
    exact hit.1 _ (by omega) (Or.inr (by omega))

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.constant_added
