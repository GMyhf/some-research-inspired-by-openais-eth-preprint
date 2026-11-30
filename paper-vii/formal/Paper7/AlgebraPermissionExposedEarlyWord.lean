import Paper7.AlgebraPermissionExposedEarlyFlag
import Paper7.AlgebraPermissionExposedHeadCopy

/-! The early answers are real finite words. An empty clause clears
every output bit. A clause-free input has the single set bit for all
2^n assignments, including when n is zero. -/
namespace Paper7.PermissionExposedEarlyWord
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation ResidueSlices
def mask (w src bad dst:Term d):Family d:=
  mapTemplate w (src.up.plus (index d)) bad.up dst (fun x e=>x && !e)
theorem masked (w src bad dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool)
    (old:src.eval v+w.eval v≤dst.eval v) (flag:bad.eval v<dst.eval v):
    view (rows 0 m ((mask w src bad dst).rows v)) (dst.eval v) (w.eval v)=
      if m (bad.eval v) then BitStream.low (w.eval v) 0 [] else view m (src.eval v) (w.eval v):=by
  rw [mask,map_template]
  have a (i:ℕ):(src.up.plus (index d)).eval (extend v i)=src.eval v+i:=by
    change src.up.eval (extend v i)+(index d).eval (extend v i)=_;rw [Term.lifted,PermissionExposedReplySlice.index_eval]
  have b (i:ℕ):bad.up.eval (extend v i)=bad.eval v:=Term.lifted ..
  rw [map_disjoint _ _ _ _ _ _ (by intro i hi;left;rw [a];omega) (by intro i _;left;rw [b];exact flag)]
  cases e:m (bad.eval v)
  · simp only [a,b,e,Bool.not_false,Bool.and_true,Bool.false_eq_true,ite_false,view_ofFn]
  · simp only [a,b,e,Bool.not_true,Bool.and_false,ite_true,low_digits,Nat.zero_testBit]

def mark (n bad:Term d):Formula (d+1):=.branch (index d) n.up (.same false (.bit bad.up)) (.fixed false)
def constant (w n bad dst:Term d):Family d:=paint w dst (mark n bad)
theorem constant_ (w n bad dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (flag:bad.eval v<dst.eval v):
    view (rows 0 m ((constant w n bad dst).rows v)) (dst.eval v) (w.eval v)=
      BitStream.low (w.eval v) (if m (bad.eval v) then 0 else 2^(n.eval v)) []:=by
  have law (i:ℕ):let t:=extend v i
      (mark n bad).safe t (dst.eval v) ∧ (mark n bad).value t m=(if i=n.eval v then !m (bad.eval v) else false):=by
    dsimp only
    apply Formula.branch_yields (index d) n.up _ _ (extend v i) m (dst.eval v)
    · intro hit
      rw [PermissionExposedReplySlice.index_eval,Term.lifted] at hit
      rw [if_pos hit]
      refine ⟨⟨?_,trivial⟩,?_⟩
      · change bad.up.eval (extend v i)<dst.eval v;rw [Term.lifted];exact flag
      · rw [Formula.same_value]
        change decide (m (bad.up.eval (extend v i))=false)=(!m (bad.eval v));rw [Term.lifted]
        cases m (bad.eval v) <;> rfl
    · intro no
      rw [PermissionExposedReplySlice.index_eval,Term.lifted] at no
      rw [if_neg no];exact Formula.fixed_yields ..
  obtain ⟨act,_⟩:=painted w dst (mark n bad) v m (fun j _=>(law j).1)
  rw [view_ofFn,low_digits];apply congrArg List.ofFn;funext i
  have r:rows 0 m ((constant w n bad dst).rows v) (dst.eval v+i.val:ℕ)=
      (if i.val=n.eval v then !m (bad.eval v) else false):=(act i).trans (law i.val).2
  rw [r];cases e:m (bad.eval v) <;> simp [Nat.testBit_two_pow,eq_comm]

#print axioms masked
#print axioms constant_
end Paper7.PermissionExposedEarlyWord
