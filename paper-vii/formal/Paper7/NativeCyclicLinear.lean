import Paper7.NativeCyclicWords
import Paper7.NativePublicWord

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem linear_coefficient (n r a i:ℕ) (nlarge:1<n) (rlarge:1<r) (small:a<n) (ir:i<r):
    (cyclicLinear n r a (i:ZMod r)).val=if i=0 then a else if i=1 then 1 else 0:=by
  letI:Fact (1<n):=⟨nlarge⟩
  have zero:((i:ZMod r)=0)↔i=0:=by
    rw [←Nat.cast_zero,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ir,Nat.zero_mod]
  have one:((i:ZMod r)=1)↔i=1:=by
    rw [←Nat.cast_one,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ir,Nat.mod_eq_of_lt rlarge]
  have zi:((0:ZMod r)=(i:ZMod r))↔i=0:=eq_comm.trans zero
  have oi:((1:ZMod r)=(i:ZMod r))↔i=1:=eq_comm.trans one
  change ((Finsupp.single (1:ZMod r) (1:ZMod n)) (i:ZMod r)+
    (Finsupp.single (0:ZMod r) (a:ZMod n)) (i:ZMod r)).val=_
  simp only [Finsupp.single_apply,zi,oi]
  by_cases iz:i=0
  · have ineq:i≠1:=by omega
    rw [if_pos iz,if_neg ineq,zero_add,ZMod.val_natCast,Nat.mod_eq_of_lt small]
    rw [if_pos iz]
  · rw [if_neg iz]
    by_cases io:i=1
    · rw [if_pos io,add_zero,ZMod.val_one]
      rw [if_neg iz,if_pos io]
    · rw [if_neg io,add_zero,ZMod.val_zero]
      rw [if_neg iz,if_neg io]

def linearProgram (w r value dst:Term h):Family h:=
  .seq (zeroTemplate (sizeT w r) dst)
    (.seq (NativePublicWord.fill w value dst (workT w r dst))
      (NativePublicWord.fill w (.constant 1) (dst.plus w) (workT w r dst)))

theorem linear_written (w r value dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) (large:1<n) (rlarge:1<r.eval v) (positive:0<w.eval v) (small:value.eval v<n):
    let out:=rows 0 m ((linearProgram w r value dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧
      Rep (w.eval v) (r.eval v) out (dst.eval v) (cyclicLinear n (r.eval v) (value.eval v)):=by
  let start:=rows 0 m (zeroRows (w.eval v*r.eval v) (dst.eval v))
  let first:=rows 0 start ((NativePublicWord.fill w value dst (workT w r dst)).rows v)
  let out:=rows 0 first ((NativePublicWord.fill w (.constant 1) (dst.plus w) (workT w r dst)).rows v)
  have cap:(workT w r dst).eval v=dst.eval v+w.eval v*r.eval v:=by
    simp only [workT,Term.plus,Term.eval,Bin.eval,Term.times_value]
  have enough:dst.eval v+2*w.eval v≤(workT w r dst).eval v:=by
    have h:=Nat.mul_le_mul_left (w.eval v) rlarge
    rw [Nat.mul_succ] at h
    rw [cap]
    nlinarith
  have filled:=NativePublicWord.filled w value dst (workT w r dst) v start positive (by omega)
  have unit:=NativePublicWord.filled w (.constant 1) (dst.plus w) (workT w r dst) v first positive
    (by change dst.eval v+w.eval v+w.eval v≤_;omega)
  have old:∀i:ℕ,i<dst.eval v → out i=m i:=by
    intro i hi
    have last:=unit.1 i (by omega) (Or.inl (by change i<dst.eval v+w.eval v;omega))
    exact last.trans ((filled.1 i (by omega) (Or.inl hi)).trans (map_old _ _ _ _ _ _ i hi))
  have data:Rep (w.eval v) (r.eval v) out (dst.eval v) (cyclicLinear n (r.eval v) (value.eval v)):=by
    intro i hi
    rw [linear_coefficient n _ _ i large rlarge small hi]
    by_cases iz:i=0
    · rw [if_pos iz,iz,Nat.mul_zero,Nat.add_zero]
      apply (below_view first out (dst.eval v+w.eval v) _ _ ?_ le_rfl).trans filled.2
      intro j hj
      exact unit.1 j (by omega) (Or.inl hj)
    · rw [if_neg iz]
      by_cases io:i=1
      · rw [if_pos io,io,Nat.mul_one]
        exact unit.2
      · rw [if_neg io]
        have address:dst.eval v+2*w.eval v≤dst.eval v+w.eval v*i:=by
          have h:=Nat.mul_le_mul_left (w.eval v) (show 2 ≤ i by omega)
          nlinarith
        have within:dst.eval v+w.eval v*i+w.eval v≤(workT w r dst).eval v:=by
          have h:=Nat.mul_le_mul_left (w.eval v) hi
          rw [Nat.mul_succ] at h
          rw [cap]
          omega
        have same:view out (dst.eval v+w.eval v*i) (w.eval v)=view start (dst.eval v+w.eval v*i) (w.eval v):=by
          apply view_congr
          intro j hj
          exact (unit.1 _ (by omega) (Or.inr (by change dst.eval v+w.eval v+w.eval v≤_;omega))).trans
            (filled.1 _ (by omega) (Or.inr (by omega)))
        rw [same]
        have all_:=zero_value (w.eval v*r.eval v) (dst.eval v) m
        apply (low_at ..).mpr
        intro j
        have h:=(low_at ..).mp all_ ⟨w.eval v*i+j.val,by rw [cap] at within;omega⟩
        simpa only [Nat.add_assoc,Nat.zero_testBit] using h
  simpa only [linearProgram,Family.rows,rows_append,zero_template,sizeT,Term.times_value] using And.intro old data

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.linear_written
