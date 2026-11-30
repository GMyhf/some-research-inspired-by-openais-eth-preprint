import Paper7.NativeFamilyGuardTemplate

/-! An explicit no-op endpoint makes the complete output interval
part of the guard's computed physical address bound, including empty
or zero-width arithmetic and a disabled whole computation. -/
namespace Paper7.NativeGuardLive
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def anchor (F:Family k) (live:Term k):Family k:=.seq F (gateTemplate live live live (fun x _=>x))
def code (F:Family k) (flag live:Term k):Family k:=NativeFamilyGuard.template (anchor F live) flag

theorem anchor_rows (F:Family k) (live:Term k) (v:Fin k→ℕ):
    (anchor F live).rows v=F.rows v++[gate (live.eval v) (live.eval v) (live.eval v) (fun x _=>x)]:=rfl

theorem unchanged (F:Family k) (live:Term k) (v:Fin k→ℕ) (m:ℤ→Bool):
    rows 0 m ((anchor F live).rows v)=rows 0 m (F.rows v):=by
  rw [anchor_rows,rows_append]
  funext j
  change writeRow 0 (rows 0 m (F.rows v)) (gate (live.eval v) (live.eval v) (live.eval v) (fun x _=>x)) j=_
  rw [gate_value]
  split
  · next eq=>rw [eq]
  · rfl

theorem bound (F:Family k) (flag live:Term k) (v:Fin k→ℕ):
    live.eval v<(NativeFamilyGuard.ceiling (anchor F live) flag).eval v:=by
  have inside:=NativeFamilyGuard.inside_ceiling (anchor F live) flag v
  have last:gate (live.eval v) (live.eval v) (live.eval v) (fun x _=>x)∈(anchor F live).rows v:=by
    rw [anchor_rows]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact (inside _ last).2.2

theorem value (F:Family k) (flag live:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (j:ℕ) (hj:j≤live.eval v):
    rows 0 m ((code F flag live).rows v) j=
      if m (flag.eval v) then rows 0 m (F.rows v) j else m j:=by
  have exact_:=NativeFamilyGuard.executed (anchor F live) flag v m j (hj.trans_lt (bound F flag live v))
  rw [unchanged] at exact_
  exact exact_

#print axioms unchanged
#print axioms bound
#print axioms value
end Paper7.NativeGuardLive
