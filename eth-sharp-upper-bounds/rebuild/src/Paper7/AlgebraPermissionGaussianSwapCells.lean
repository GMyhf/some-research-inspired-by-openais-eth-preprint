import Paper7.AlgebraPermissionGaussianPivotTable
import Paper7.AlgebraPermissionGaussianRectangle
import Paper7.NativeBinaryMux

/-! Actual old-row values after a first-hit pivot transposition. A
whole-word selector forms the new first row. Later rows conditionally
take the saved original row zero, using their own actual pivot flag. -/
set_option maxHeartbeats 1500000
namespace Paper7.PermissionGaussianSwapCells
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def firstCode (w n:ℕ) (A:ℕ→ℕ) (flags dst tmp:ℕ):List Row:=
  selectRows w n A flags tmp++copyRows w (selectedAt tmp w n) dst
def tailCode (w first old flag dst tmp:ℕ):List Row:=muxRows w first old flag tmp++copyRows w (tmp+2*w) dst

def firstT (w n:Term k) (A:Term (k+1)) (flags dst tmp:Term k):Family k:=
  .seq (selectTemplate w n A flags tmp) (copyTemplate w (selectedTerm tmp w n) dst)
def tailT (w first old flag dst tmp:Term k):Family k:=
  .seq (muxTemplate w first old flag tmp) (copyTemplate w (tmp.plus ((Term.constant 2).times w)) dst)

theorem first_printed (w n:Term k) (A:Term (k+1)) (flags dst tmp:Term k) (v:Fin k→ℕ):
    (firstT w n A flags dst tmp).rows v=
      firstCode (w.eval v) (n.eval v) (fun i=>A.eval (extend v i)) (flags.eval v) (dst.eval v) (tmp.eval v):=by
  simp only [firstT,Family.rows,select_template,copy_template,selected_term,firstCode]
theorem tail_printed (w first old flag dst tmp:Term k) (v:Fin k→ℕ):
    (tailT w first old flag dst tmp).rows v=tailCode (w.eval v) (first.eval v) (old.eval v) (flag.eval v) (dst.eval v) (tmp.eval v):=by
  simp only [tailT,Family.rows,mux_template,copy_template,Term.plus,Term.times_value,Term.eval,Bin.eval,tailCode]

theorem first (w n:ℕ) (A:ℕ→ℕ) (flags dst tmp:ℕ) (m:ℤ→Bool) (r:Fin n) (x:Word w)
    (ha:∀i,i<n → A i+w≤tmp) (hf:flags+n≤tmp) (hd:dst+w≤tmp)
    (flag:∀i,i<n → m (flags+i:ℕ)=decide (i=r.val)) (val:view m (A r.val) w=encode w x):
    let R:=rows 0 m (firstCode w n A flags dst tmp)
    (∀i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w x:=by
  let s:=rows 0 m (selectRows w n A flags tmp)
  have v:=select_value w n A flags tmp r.val x.val m ha hf flag val
  rw [if_pos r.isLt] at v
  have bound:dst+w≤selectedAt tmp w n:=hd.trans (Nat.le_add_right ..)
  rw [firstCode,rows_append]
  exact ⟨fun i lo=>(copy_other _ _ _ _ s (.inl lo)).trans (select_old w n A flags tmp m i (by omega)),
    (copy_value w _ dst s (.inr bound)).trans v⟩

theorem tail (w first old flag dst tmp:ℕ) (m:ℤ→Bool) (x y:Word w)
    (ha:first+w≤tmp) (hb:old+w≤tmp) (hf:flag<tmp) (hd:dst+w≤tmp)
    (left:view m first w=encode w x) (right:view m old w=encode w y):
    let R:=rows 0 m (tailCode w first old flag dst tmp)
    (∀i:ℕ,i<dst → R i=m i) ∧ view R dst w=encode w (if m flag then x else y):=by
  let s:=rows 0 m (muxRows w first old flag tmp)
  have v:=mux_value w first old flag tmp m ha hb hf
  rw [left,right] at v
  rw [tailCode,rows_append]
  refine ⟨fun i lo=>(copy_other _ _ _ _ s (.inl lo)).trans (mux_old w first old flag tmp m i (by omega)),?_⟩
  rw [copy_value _ _ _ s (.inr (by omega)),v];cases m flag <;> rfl

#print axioms first
#print axioms tail
end Paper7.PermissionGaussianSwapCells
