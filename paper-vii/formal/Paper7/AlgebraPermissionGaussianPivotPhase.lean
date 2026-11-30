import Paper7.AlgebraPermissionGaussianPivotBits
import Paper7.AlgebraPermissionDivisionBits

/-! Test the current table entry against the actual zero register.
Two further ordinary Boolean rows produce the first-hit flag and the
prefix bit for the following candidate. All earlier candidates survive. -/
namespace Paper7.PermissionGaussianPivotPhase
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def prefix_ (w d i:ℕ):=d+w+5*i
def cmp (w d i:ℕ):=prefix_ w d i+1
def mark (w d i:ℕ):=prefix_ w d i+4

def code_ (w a d i:ℕ):List Row:=lessRows w d a (cmp w d i)++
  [gate (cmp w d i) (prefix_ w d i) (mark w d i) (fun hit was=>hit && !was),
    gate (prefix_ w d i) (cmp w d i) (prefix_ w d (i+1)) (· || ·)]

def prefT (w d i:Term n):=(d.plus w).plus ((Term.constant 5).times i)
def markT (w d i:Term n):=(prefT w d i).plus (.constant 4)
def emit (w a d i:Term n):Family n:=
  let c:=(prefT w d i).plus (.constant 1)
  .seq (lessTemplate w d a c) (.seq (gateTemplate c (prefT w d i) (markT w d i) (fun hit was=>hit && !was))
    (gateTemplate (prefT w d i) c (prefT w d (i.plus (.constant 1))) (· || ·)))

theorem printed (w a d i:Term n) (v:Fin n→ℕ):(emit w a d i).rows v=code_ (w.eval v) (a.eval v) (d.eval v) (i.eval v):=by
  simp only [emit,Family.rows,less_template,gateTemplate,prefT,markT,Term.plus,Term.times_value,Term.eval,
    Bin.eval,code_,cmp,mark,prefix_,gate,List.singleton_append]

theorem run_ (w a d i:ℕ) (m:ℤ→Bool) (x:ℕ) (ha:a+w≤d) (bx:x<2^w)
    (zero:view m d w=BitStream.low w 0 []) (entry:view m a w=BitStream.low w x []):
    let s:=rows 0 m (code_ w a d i)
    (∀t:ℕ,t<cmp w d i → s t=m t) ∧
      s (mark w d i)=(decide (0<x) && !(m (prefix_ w d i))) ∧
      s (prefix_ w d (i+1))=(m (prefix_ w d i) || decide (0<x)):=by
  let c:=cmp w d i
  let old:=prefix_ w d i
  let hit:=mark w d i
  let later:=prefix_ w d (i+1)
  let t:=rows 0 m (lessRows w d a c)
  have oc:old<c:=by unfold old c cmp;omega
  have ch:c<hit:=by unfold c hit cmp mark;omega
  have hl:hit<later:=by unfold hit later mark prefix_;omega
  have room:d+w≤c:=by unfold c cmp prefix_;omega
  have bit:t c=decide (0<x):=less_value w d a c 0 x m room (ha.trans (by omega)) (Nat.two_pow_pos _) bx zero entry
  have keep (y:ℕ) (hy:y<c):t y=m y:=PermissionDivisionBits.less_old w d a c m room (ha.trans (by omega)) y hy
  let u:=writeRow 0 t (gate c old hit (fun x y=>x && !y))
  let v:=writeRow 0 u (gate old c later (· || ·))
  have prev (j:ℕ) (hj:j<c):u j=m j:=by simp (disch:=omega) [u,gate_value,if_neg,keep j hj]
  have uc:u c=decide (0<x):=by simp (disch:=omega) [u,gate_value,if_neg,bit]
  have uh:u hit=(decide (0<x) && !(m old)):=by simp [u,gate_value,bit,keep old oc]
  simp only [code_,rows_append,rows]
  change (∀j:ℕ,j<c → v j=m j) ∧ v hit=(decide (0<x) && !(m old)) ∧ v later=(m old || decide (0<x))
  refine ⟨fun j hj=>?_,?_,?_⟩
  · simp (disch:=omega) [v,gate_value,if_neg,prev j hj]
  · simp (disch:=omega) [v,gate_value,if_neg,uh]
  · simp [v,gate_value,prev old oc,uc]


#print axioms printed
#print axioms run_
end Paper7.PermissionGaussianPivotPhase
