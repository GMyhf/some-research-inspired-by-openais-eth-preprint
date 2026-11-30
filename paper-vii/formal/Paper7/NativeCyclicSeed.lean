import Paper7.NativeCyclicPowerLoop
import Paper7.NativeRadixEvaluate

namespace Paper7.NativeCyclicMachine
open NativeAKS NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def unitProgram (w r dst:Term h):Family h:=
  .seq (NativeRadixEvaluate.powerWord (.constant 0) w dst)
    (zeroTemplate (w.times (r.minus (.constant 1))) (dst.plus w))

theorem unit_written (w r dst:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (n:ℕ) (large:1<n) [NeZero (r.eval v)]:
    let out:=rows 0 m ((unitProgram w r dst).rows v)
    (∀i:ℕ,i<dst.eval v → out i=m i) ∧ Rep (w.eval v) (r.eval v) out (dst.eval v) (1:Cyclic n (r.eval v)):=by
  letI:Fact (1<n):=⟨large⟩
  let start:=rows 0 m ((NativeRadixEvaluate.powerWord (.constant 0) w dst).rows v)
  let out:=rows 0 start (zeroRows (w.eval v*(r.eval v-1)) (dst.eval v+w.eval v))
  have first:=NativeRadixEvaluate.power_written (.constant 0:Term h) w dst v m
  have one:view start (dst.eval v) (w.eval v)=BitStream.low (w.eval v) 1 []:=by
    simpa only [Term.eval,pow_zero] using first.1
  have keptOne:view out (dst.eval v) (w.eval v)=BitStream.low (w.eval v) 1 []:=
    (below_view start out (dst.eval v+w.eval v) _ _ (fun i hi=>map_old _ _ _ _ _ _ i hi) le_rfl).trans one
  simp only [unitProgram,Family.rows,rows_append,zero_template,Term.times_value,Term.minus,Term.plus,Term.eval,Bin.eval]
  refine ⟨fun i hi=>(map_old _ _ _ _ _ _ i (by omega)).trans (first.2 i hi),?_⟩
  intro i hi
  by_cases iz:i=0
  · subst i
    simpa only [Nat.mul_zero,Nat.add_zero,Nat.cast_zero,AddMonoidAlgebra.one_def,Finsupp.single_eq_same,ZMod.val_one] using keptOne
  · have nonzero:(i:ZMod (r.eval v))≠0:=by
      intro z
      have val:=congrArg ZMod.val z
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi,ZMod.val_zero] at val
      exact iz val
    have coeff:((1:Cyclic n (r.eval v)) (i:ZMod (r.eval v))).val=0:=by
      rw [AddMonoidAlgebra.one_def,Finsupp.single_eq_of_ne nonzero,ZMod.val_zero]
    rw [coeff]
    have all_:=zero_value (w.eval v*(r.eval v-1)) (dst.eval v+w.eval v) start
    apply (low_at ..).mpr
    intro j
    have idx:i-1<r.eval v-1:=by omega
    have bound:w.eval v*(i-1)+j.val<w.eval v*(r.eval v-1):=by
      have h:=Nat.mul_le_mul_left (w.eval v) idx
      rw [Nat.mul_succ] at h
      omega
    have bit:=(low_at ..).mp all_ ⟨w.eval v*(i-1)+j.val,bound⟩
    have address:dst.eval v+w.eval v+(w.eval v*(i-1)+j.val)=dst.eval v+w.eval v*i+j.val:=by
      rw [Nat.mul_sub_left_distrib]
      have h:=Nat.mul_le_mul_left (w.eval v) (show 1 ≤ i by omega)
      simp only [Nat.mul_one] at h ⊢
      omega
    simpa only [address,Nat.zero_testBit] using bit

end Paper7.NativeCyclicMachine
#print axioms Paper7.NativeCyclicMachine.unit_written
