import Paper7.NativeUnaryHeaderFormula
import Paper7.NativeOneHotParameter
import Paper7.NativeMeasuredSliceFields

/-! Decode the actual unary length of a returned byte block at a
computed offset. Positive and zero payload bits are copied into
separate physical validity and data windows. -/
namespace Paper7.PermissionExposedReplySlice
open NativeBinary NativeUnaryHeader WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation ResidueSlices

theorem index_eval (v:Fin d→ℕ) (j:ℕ):(index d).eval (extend v j)=j:=by simp only [index,Term.eval,extend,Fin.lastCases_last]

def Head (m:ℤ→Bool) (a n:ℕ):Prop:=(∀i<n,m (a+i:ℕ)=true) ∧ m (a+n:ℕ)=false
theorem unique {m:ℤ→Bool} {a x y:ℕ} (hx:Head m a x) (hy:Head m a y):x=y:=by
  rcases lt_trichotomy x y with h|h|h
  · exact Bool.noConfusion (hx.2.symm.trans (hy.1 x h))
  · exact h
  · exact Bool.noConfusion (hy.2.symm.trans (hx.1 y h))

def test (a n:Term d):Formula d:=
  .binary (· && ·) (every n (.bit (a.up.plus (index d)))) (.same false (.bit (a.plus n)))
theorem tested (a n:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    (test a n).value v m=true ↔ Head m (a.eval v) (n.eval v):=by
  rw [test,Formula.binary_value,Bool.and_eq_true,every_value,Formula.same_value]
  simp only [UniformTableau.bit_value,Term.plus,Term.eval,Bin.eval,Term.lifted,index,extend,Fin.lastCases_last,decide_eq_true_eq];rfl
theorem safe (a n:Term d) (v:Fin d→ℕ) (bound:ℕ) (room:a.eval v+n.eval v<bound):
    (test a n).safe v bound:=by
  refine ⟨every_safe n _ v bound (fun j hj=>?_),⟨room,trivial⟩⟩
  change a.up.eval (extend v j)+(index d).eval (extend v j)<bound
  rw [Term.lifted,index_eval];omega

def afterT (a w:Term d):=(a.plus w).plus (.constant 1)
def kept (L dst:Term d):=dst.plus (L.plus L)
def body (L a dst:Term d):Family (d+1):=
  NativeMeasuredSlice.emit (afterT a.up (index d)) (index d) L.up dst.up
def program (L a dst:Term d):Family d:=
  NativeOneHotParameter.code (body L a dst) (L.plus (.constant 1)) (kept L dst) (test a.up (index d))

theorem evaluated (L a dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (w:ℕ) (fits:w≤L.eval v)
    (gap:a.eval v+2*L.eval v+1≤dst.eval v) (header:Head m (a.eval v) w):
    let out:=rows 0 m ((program L a dst).rows v)
    (∀i<L.eval v,out (dst.eval v+i:ℕ)=decide (i<w)) ∧
      view out (dst.eval v+L.eval v) w=view m (a.eval v+w+1) w:=by
  let b:=body L a dst;let k:=kept L dst;let size:=L.plus (.constant 1);let u:=extend v w
  let mid:=rows 0 m (b.rows u);let final_:=rows 0 m ((program L a dst).rows v)
  have width_:(index d).eval u=w:=index_eval ..
  have place_:(afterT a.up (index d)).eval u=a.eval v+w+1:=by
    change a.up.eval u+(index d).eval u+1=_;rw [Term.lifted,width_]
  have fee:=NativeFieldChoice.live_bound b size k v
  have ke:k.eval v=dst.eval v+(L.eval v+L.eval v):=rfl
  let base:=NativeOneHotParameter.flagBase b size k
  have below:k.eval v<base.eval v:=fee
  have limit_:dst.eval v+(L.eval v+L.eval v)<(NativeOneHotParameter.flagBase b size k).eval v:=by rw [←ke];exact below
  obtain ⟨tags,items⟩:=NativeMeasuredSlice.written (afterT a.up (index d)) (index d) L.up dst.up u m
    (by rw [place_,width_,Term.lifted];omega)
  rw [Term.lifted,Term.lifted,width_] at tags items
  rw [place_] at items
  have selected_:=NativeOneHotParameter.chosen b size k (test a.up (index d)) v m w
    (by change w<L.eval v+1;omega) (by
      intro j hj;change j<L.eval v+1 at hj
      apply safe;rw [Term.lifted,index_eval];omega) (by
      intro j _;apply Bool.eq_iff_iff.mpr
      rw [tested,Term.lifted,index_eval,decide_eq_true_eq]
      exact ⟨fun x=>unique x header,fun eq=>eq ▸ header⟩)
  dsimp only
  refine ⟨fun i hi=>(selected_ _ (by omega)).trans (tags _ hi),?_⟩
  apply Eq.trans _ items;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
  exact selected_ _ (by have:=i.isLt;omega)

#print axioms evaluated
end Paper7.PermissionExposedReplySlice
