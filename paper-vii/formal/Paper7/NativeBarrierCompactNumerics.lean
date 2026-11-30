import Paper7.NativeBarrierCompactFields

noncomputable section
namespace Paper7.NativeBarrierCompact.Writer
open NativeBarrierFamily NativeBarrierGeometry NativeBarrier NativeBarrierSeats NativeBinary
open NativePhysicalSlots.File NativePhysicalSlots.Stream PermissionBarePhysicalField PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree
attribute [local instance] Classical.propDecidable

def budget:Term 7:=(((R.times R).times copies_).times L).plus limit
def emit (f:Field 7):Plan 7:=fieldWord payload budget W f

theorem budget_value (q:Query):budget.eval q.params=count q.x+
    (q.x.h+64^arity q.x+2^arity q.x+copies q.x.h+
      NativeBarrierCode.base (arity q.x) (copies q.x.h)+q.index.val+width q.x.h+8):=by
  change (((R.times R).times copies_).times L).eval q.params+_=_
  rw [Term.times_value,Term.times_value,Term.times_value]
  rfl

theorem budget_bounds (q:Query):count q.x<budget.eval q.params ∧ width q.x.h≤budget.eval q.params:=by
  have form:budget.eval q.params=count q.x+limit.eval q.params:=by
    change (((R.times R).times copies_).times L).eval q.params+_=_
    rw [Term.times_value,Term.times_value,Term.times_value]
    rfl
  have pos:0<limit.eval q.params:=by change 0<_+8;exact Nat.add_pos_right _ (by decide)
  have w:width q.x.h≤limit.eval q.params:=by
    change width q.x.h≤_+width q.x.h+8
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  rw [form]
  exact ⟨Nat.lt_add_of_pos_right pos,w.trans (Nat.le_add_left _ _)⟩

theorem budget_positive (q:Query):0<budget.eval q.params:=(Nat.zero_le _).trans_lt (budget_bounds q).1

theorem emit_value (q:Query) (m:ℤ→Bool) (C:ℕ) (f:Field 7) (x:ℕ)
    (grid:Powers m (payload.eval q.params) (budget.eval q.params) C)
    (known:Exact f q.params m C x) (bound:x≤count q.x):
    text_ (budget.eval q.params) m C (emit f) q.params=CircuitEncoding.Code.field (width q.x.h) x:=by
  have B:=budget_bounds q
  have mass:count q.x≤q.x.h^2:=by rw [count_mass];exact (size q.x.h q.x.large).1
  exact fieldWord_ payload budget W f (budget.eval q.params) q.params m C x grid known
    (bound.trans_lt B.1) B.2 B.2 (bound.trans B.1.le)
    ((bound.trans mass).trans_lt ((Nat.lt_succ_self _).trans (width_fits q.x.h)))

def numeric:Fin 7→Plan 7:=
  ![emit (input edge),
    switch (markTest false) (emit (input (.constant 0))) (emit (input (edge.plus (.constant 1)))),
    emit page_,emit slot_,emit rowWord,emit colWord,
    switch (markTest false) (emit port_) (emit (input (.constant 0)))]

theorem numeric_value (q:Query) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (payload.eval q.params) (budget.eval q.params) C) (j:Fin 7):
    text_ (budget.eval q.params) m C (numeric j) q.params=
      CircuitEncoding.Code.field (width q.x.h) (numbers q.x q.wire j):=by
  have zero:=emit_value q m C (input (.constant 0)) 0 grid
    (entered (.constant 0) q.params m C) (Nat.zero_le _)
  fin_cases j
  · change text_ _ _ _ (emit (input edge)) _=CircuitEncoding.Code.field _ ((numbered q.x q.wire).val)
    rw [q.number]
    exact emit_value q m C _ _ grid (entered edge q.params m C) q.index.isLt.le
  · change text_ _ _ _ (switch (markTest false) _ _) _=CircuitEncoding.Code.field _ (column q.x (owner q.x q.wire))
    rw [switch_,data_test,column_formula,q.number]
    by_cases hm:main q.x q.wire=true
    · rw [if_pos hm,if_pos hm];exact zero
    · rw [if_neg hm,if_neg hm]
      exact emit_value q m C _ _ grid (entered (edge.plus (.constant 1)) q.params m C) q.index.isLt
  · change text_ _ _ _ (emit page_) _=CircuitEncoding.Code.field _
      (NativeBarrierCode.packet (arity q.x) 64 (copies q.x.h) q.z.1).val
    exact emit_value q m C _ _ grid (page_exact q m C) (numbers_bound q.x q.wire 2)
  · change text_ _ _ _ (emit slot_) _=CircuitEncoding.Code.field _ q.z.2.val
    exact emit_value q m C _ _ grid (slot_exact q m C) (numbers_bound q.x q.wire 3)
  · change text_ _ _ _ (emit rowWord) _=CircuitEncoding.Code.field _
      (NativeBarrierCode.word (arity q.x) 64 (cell q.z).1).val
    exact emit_value q m C _ _ grid (row_exact q m C) (numbers_bound q.x q.wire 4)
  · change text_ _ _ _ (emit colWord) _=CircuitEncoding.Code.field _
      (NativeBarrierCode.word (arity q.x) 64 (cell q.z).2).val
    exact emit_value q m C _ _ grid (col_exact q m C) (numbers_bound q.x q.wire 5)
  · change text_ _ _ _ (switch (markTest false) _ _) _=CircuitEncoding.Code.field _ (port q.x q.wire)
    rw [switch_,data_test,port_formula,q.number]
    by_cases hm:main q.x q.wire=true
    · rw [if_pos hm,if_pos hm]
      exact emit_value q m C _ _ grid (port_exact q m C)
        ((Nat.div_le_self _ _).trans ((Nat.sub_le _ _).trans q.index.isLt.le))
    · rw [if_neg hm,if_neg hm];exact zero

def numerics:Plan 7:=append (List.ofFn numeric)

theorem numerics_value (q:Query) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (payload.eval q.params) (budget.eval q.params) C):
    text_ (budget.eval q.params) m C numerics q.params=fields (width q.x.h) (numbers q.x q.wire):=by
  rw [numerics,append_,List.flatMap_def,List.map_ofFn]
  exact congrArg List.flatten (congrArg List.ofFn (funext (numeric_value q m C grid)))

end Paper7.NativeBarrierCompact.Writer
#print axioms Paper7.NativeBarrierCompact.Writer.numerics_value
