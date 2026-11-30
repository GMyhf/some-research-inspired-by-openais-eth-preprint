import Paper7.NativeDfsOriginWordNat
import Paper7.NativeHermiteRegisterOp

/-! A single original rational row contributes to all returned
coordinates. Each entry is widened from its own nominal width, and
its product is added to the one live accumulator vector. -/
namespace Paper7.NativeDfsOrigin.WordRows
open NativeBinary FinitePrecision WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def cell (a n i:Term h):Term h:=a.plus (n.times i)
def component (a n i:ℕ):ℕ:=a+n*i
theorem cell_value (a n i:Term h) (v:Fin h→ℕ):
    (cell a n i).eval v=component (a.eval v) (n.eval v) (i.eval v):=by
  simp only [cell,component,Term.plus,Term.eval,Bin.eval,Term.times_value]
theorem end_cell (a n i count:ℕ) (small:i<count):component a n i+n≤component a n count:=by
  dsimp [component];have b:=NativeHermiteMachine.before n i count small;omega

def index (h:ℕ):Term (h+1):=.var (Fin.last h)
def entry (n w src scale dst d:Term h):Family (h+1):=
  update n.up w.up (cell src.up n.up (index h)) scale.up (cell dst.up w.up (index h)) d.up
def vector (n w C src scale dst d:Term h):Family h:=.each C (entry n w src scale dst d)

theorem vector_value (n w C src scale dst d:Term h) (v:Fin h→ℕ) (m:ℤ→Bool)
    (x:ℕ→Word (n.eval v)) (y:ℕ→Word (w.eval v)) (c:Word (w.eval v))
    (width:n.eval v≤w.eval v) (inputs:component (src.eval v) (n.eval v) (C.eval v)≤dst.eval v)
    (outputs:component (dst.eval v) (w.eval v) (C.eval v)≤scale.eval v) (coef:scale.eval v+w.eval v≤d.eval v)
    (raw:∀i<C.eval v,view m (component (src.eval v) (n.eval v) i) (n.eval v)=encode _ (x i))
    (old:∀i<C.eval v,view m (component (dst.eval v) (w.eval v) i) (w.eval v)=encode _ (y i))
    (factor:view m (scale.eval v) (w.eval v)=encode _ c):
    let out:=rows 0 m ((vector n w C src scale dst d).rows v)
    (∀j:ℕ,j<d.eval v → (j < dst.eval v ∨ component (dst.eval v) (w.eval v) (C.eval v) ≤ j) → out j=m j) ∧
      ∀i<C.eval v,view out (component (dst.eval v) (w.eval v) i) (w.eval v)=encode _ (c*((x i).val:Word (w.eval v))+y i):=by
  let X:=src.eval v;let A:=dst.eval v;let K:=n.eval v;let W:=w.eval v;let D:=d.eval v;let L:=C.eval v;let b:=scale.eval v
  let F:=entry n w src scale dst d
  let state:=fun j=>rows 0 m ((List.range j).flatMap (fun i=>F.rows (extend v i)))
  have lim:A≤b:=(Nat.le_add_right A _).trans outputs
  have room:b≤D:=(Nat.le_add_right b _).trans coef
  have loop (j:ℕ) (hj:j≤L):
      (∀r:ℕ,r<D → (r<A ∨ component A W j≤r) → state j r=m r) ∧
      ∀i<j, view (state j) (component A W i) W=encode _ (c*((x i).val:Word W)+y i):=by
    induction j with
    | zero=>exact ⟨fun _ _ _=>rfl,fun _ h=>False.elim (Nat.not_lt_zero _ h)⟩
    | succ j ih=>
      have small:j<L:=hj
      have prior:=ih small.le
      let ev:=extend v j
      have ix:(index h).eval ev=j:=by simp only [index,Term.eval,ev,extend,Fin.lastCases_last]
      have target:(cell dst.up w.up (index h)).eval ev=component A W j:=by rw [cell_value,ix,Term.lifted,Term.lifted]
      have source:(cell src.up n.up (index h)).eval ev=component X K j:=by rw [cell_value,ix,Term.lifted,Term.lifted]
      have rawEnd:component X K j+K≤A:=(end_cell X K j L small).trans inputs
      have cellEnd:component A W j+W≤b:=(end_cell A W j L small).trans outputs
      have nextcell:component A W (j+1)=component A W j+W:=by simp [component,Nat.mul_succ,Nat.add_assoc]
      have valX:view (state j) (component X K j) K=encode _ (x j):=
        (view_congr _ _ _ _ (fun i hi=>prior.1 _ (by omega) (Or.inl (by omega)))).trans (raw j small)
      have valA:view (state j) (component A W j) W=encode _ (y j):=
        (view_congr _ _ _ _ (fun i hi=>prior.1 _ (by omega) (Or.inr (by omega)))).trans (old j small)
      have cf:view (state j) b W=encode _ c:=
        (view_congr _ _ _ _ (fun i hi=>prior.1 _ (by omega) (Or.inr (by omega)))).trans factor
      have step_:=update_bits n.up w.up (cell src.up n.up (index h)) scale.up (cell dst.up w.up (index h)) d.up ev (state j) (x j).val c.val (y j).val
      simp only [source,target] at step_
      simp only [ev,Term.lifted] at step_
      have core:=step_ (ZMod.val_lt _) width (rawEnd.trans (lim.trans room)) coef (cellEnd.trans room) valX cf valA
      have bits_:BitStream.low W (c.val*(x j).val+(y j).val) []=encode W (c*((x j).val:Word W)+y j):=by
        rw [←encode_cast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
      have after_:state (j+1)=rows 0 (state j) (F.rows ev):=by
        simp only [state,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append,ev]
      rw [after_];refine ⟨?_,?_⟩
      · intro r hr outside
        have base_:A≤component A W j:=Nat.le_add_right ..;rw [nextcell] at outside
        exact (core.1 _ hr (by omega)).trans (prior.1 _ hr (by omega))
      · intro i hi;rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with before_|rfl
        · have below:=end_cell A W i j before_
          exact (view_congr _ (state j) _ _ (fun r hr=>core.1 _ (by omega) (Or.inl (by omega)))).trans (prior.2 i before_)
        · exact core.2.trans bits_
  exact loop L le_rfl
end Paper7.NativeDfsOrigin.WordRows
#print axioms Paper7.NativeDfsOrigin.WordRows.vector_value
