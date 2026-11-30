import Paper7.QuantumFairPhysicalRound

namespace Paper7.QuantumFairPhysical
open WordSimulation.MultiTape
theorem displacement_bound (d:Fin 3):-1≤displacement d ∧ displacement d≤1:=by fin_cases d <;>decide
theorem one_head (M:Machine Q k B) (w:ℕ→Bool) (c:State Q k B) (i:Fin k):
    c.head i-1≤(tick M w c).head i ∧ (tick M w c).head i≤c.head i+1:=by
  cases d:M.transition c.control c.observe with
  | stop=>simp [tick,d]
  | deterministic op=>have h:=displacement_bound (op.move i);simp [tick,d,exec];omega
  | request a b=>
    let op:=if w c.coinHead then b else a
    have h:=displacement_bound (op.move i)
    change c.head i-1≤(tick M w c).head i ∧ (tick M w c).head i≤c.head i+1
    rw [tick,d];change c.head i-1≤c.head i+displacement (op.move i) ∧ c.head i+displacement (op.move i)≤c.head i+1
    omega
theorem clock_heads (M:Machine Q k B) (w:ℕ→Bool) (c:State Q k B) (t:ℕ) (i:Fin k):
    c.head i-(t:ℤ)≤(trace M w c t).head i ∧ (trace M w c t).head i≤c.head i+(t:ℤ):=by
  induction t with
  | zero=>simp [trace]
  | succ t ih=>have h:=one_head M w (trace M w c t) i;rw [trace];omega
theorem zero_stays (M:Machine Q k B) (w:ℕ→Bool) (c:State Q k B) (t:ℕ) (home:∀i,c.head i=0):
    stays M w c t t:=by
  intro j le_ i;have h:=clock_heads M w c j i;rw [home] at h;omega
theorem joined (M:Machine Q k B) (w:ℕ→Bool) (c d:State Q k B) (s t S T:ℕ) (first:trace M w c s=d)
    (left:stays M w c s S) (right:stays M w d t T):stays M w c (s+t) (max S T):=by
  intro j jle i
  by_cases before:j≤s
  · have h:=left j before i;have upper:=Nat.le_max_left S T;omega
  · have h:=right (j-s) (by omega) i
    rw [show j=s+(j-s) by omega,split,first];have upper:=Nat.le_max_right S T;omega
theorem frozen (M:Machine Q k B) (w:ℕ→Bool) (c:State Q k B) (stopped:M.transition c.control c.observe=.stop) (t:ℕ):
    trace M w c t=c:=by induction t with | zero=>rfl | succ t ih=>rw [trace,ih,tick,stopped]
#print axioms joined
end Paper7.QuantumFairPhysical
