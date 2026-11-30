import Paper7.NativeBinaryChoice

/-! A RAM program counter dispatches one controller phase per
iteration. It is copied before selection, so the chosen phase may
assign the next counter or overwrite the incoming frame in place. -/
namespace Paper7.NativeDfsControl.Dispatch
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def branches (start:ℕ):List (Family k)→Family (k+1)
  | []=>.empty
  | p::ps=>.branch (.var (Fin.last k)) (.constant start) (NativeBinaryChoice.constantLift p) (branches (start+1) ps)

theorem selected (ps:List (Family k)) (start:ℕ) (i:Fin ps.length) (v:Fin k→ℕ):
    (branches start ps).rows (extend v (start+i.val))=ps[i.val].rows v:=by
  induction ps generalizing start with
  | nil=>exact Fin.elim0 i
  | cons p ps ih=>
    refine Fin.cases ?_ (fun q=>?_) i
    · simp only [branches,Family.rows,Term.eval,extend,Fin.lastCases_last,Fin.val_zero,Nat.add_zero,List.getElem_cons_zero]
      exact NativeBinaryChoice.constant_rows .. 
    · have ne:start+(q.val+1)≠start:=by omega
      have eq_:start+(q.val+1)=(start+1)+q.val:=by omega
      simp only [branches,Family.rows,Term.eval,extend,Fin.lastCases_last,Fin.val_succ,List.getElem_cons_succ]
      rw [if_neg ne,eq_]
      exact ih (start+1) q

def code (ps:List (Family k)) (pc bound:Term k):Family k:=
  NativeFieldChoice.code (branches 0 ps) (.constant ps.length) (.constant ps.length) pc bound

theorem evaluated (ps:List (Family k)) (pc bound:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (i:Fin ps.length)
    (current:view m (pc.eval v) (ps.length+1)=(BitStream.low (ps.length+1) i.val []).reverse):
    ∀j:ℕ,j≤bound.eval v → rows 0 m ((code ps pc bound).rows v) j=rows 0 m (ps[i.val].rows v) j:=by
  let stages:=branches 0 ps;let n:Term k:=.constant ps.length
  have room:ps.length≤2^(ps.length+1):=ps.length.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have result:=NativeFieldChoice.value stages n n pc bound v i.val m room i.isLt current
  have resolved:(stages.rows (extend v i.val))=ps[i.val].rows v:=by simpa only [Nat.zero_add,stages] using selected ps 0 i v
  intro j hj;exact (result j (hj.trans_lt (NativeFieldChoice.live_bound stages n bound v))).trans (congrArg (fun r=>rows 0 m r j) resolved)
end Paper7.NativeDfsControl.Dispatch
#print axioms Paper7.NativeDfsControl.Dispatch.evaluated
