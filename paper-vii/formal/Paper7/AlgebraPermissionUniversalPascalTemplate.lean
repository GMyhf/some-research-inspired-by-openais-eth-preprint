import Paper7.AlgebraPermissionUniversalPascalGrid
import Paper7.WordMultiTapeUniformFamily

/-! A fixed finite template enumerates the addresses, ripple rows
and loops of the binomial computation. Its counters contain only
public word lengths, block indices and bit addresses. -/
namespace Paper7.PermissionUniversalPascal
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def inc (x:Term k):Term k:=x.plus (.constant 1)
theorem inc_eval (x:Term k) (v:Fin k→ℕ):(inc x).eval v=x.eval v+1:=rfl

def address (w C i j:Term k):Term k:=((i.times (inc C)).plus j).times (inc w)
theorem address_eval (w C i j:Term k) (v:Fin k→ℕ):(address w C i j).eval v=addr (w.eval v) (C.eval v) (i.eval v) (j.eval v):=by
  simp only [address,Term.times_value,inc_eval,Term.plus,Term.eval,Bin.eval,addr]

def single (w d:Term k):Family k:=
  .seq (gateTemplate (.constant 0) (.constant 0) d (fun _ _=>true)) (zeroTemplate w (inc d))
theorem single_rows (w d:Term k) (v:Fin k→ℕ):(single w d).rows v=one (w.eval v) (d.eval v):=by
  simp only [single,Family.rows,gateTemplate,zero_template,inc_eval,List.singleton_append];rfl

def initial (w C:Term k):Family k:=
  .each (inc C) (single w.up (address w.up C.up (.constant 0) (.var (Fin.last k))))

theorem initial_range (w C j:ℕ):
    (List.range (j+1)).flatMap (fun q=>one w (addr w C 0 q))=start w C j:=by
  induction j with
  | zero=>simp [start]
  | succ j ih=>rw [List.range_succ,List.flatMap_append,ih,start,List.flatMap_singleton]

theorem initial_rows (w C:Term k) (v:Fin k→ℕ):(initial w C).rows v=start (w.eval v) (C.eval v) (C.eval v):=by
  simp only [initial,Family.rows,inc_eval,single_rows,address_eval,Term.lifted,Term.eval,extend,Fin.lastCases_last]
  exact initial_range ..

def cellCode (w C S i j:Term k):Family k:=addTemplate (inc w)
  (address w C i (inc j)) (address w C (inc i) j) (address w C (inc i) (inc j)) (address w C (inc S) (.constant 0)) false

theorem cell_rows (w C S i j:Term k) (v:Fin k→ℕ):(cellCode w C S i j).rows v=step (w.eval v) (C.eval v) (i.eval v) (j.eval v) (S.eval v):=by
  simp only [cellCode,add_template,address_eval,inc_eval,step,scratch,Term.eval]

def nextLine (w C S i:Term k):Family k:=
  .seq (single w (address w C (inc i) (.constant 0))) (.each C (cellCode w.up C.up S.up i.up (.var (Fin.last k))))

theorem line_range (w C S i j:ℕ):
    one w (addr w C (i+1) 0)++(List.range j).flatMap (fun q=>step w C i q S)=line w C i S j:=by
  induction j with
  | zero=>simp [line]
  | succ j ih=>rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc,ih,line]

theorem line_rows (w C S i:Term k) (v:Fin k→ℕ):(nextLine w C S i).rows v=line (w.eval v) (C.eval v) (i.eval v) (S.eval v) (C.eval v):=by
  simp only [nextLine,Family.rows,single_rows,address_eval,cell_rows,inc_eval,Term.lifted,Term.eval,extend,Fin.lastCases_last]
  exact line_range ..

def publicGrid (w C S:Term k):Family k:=
  .seq (initial w C) (.each S (nextLine w.up C.up S.up (.var (Fin.last k))))

theorem grid_range (w C S i:ℕ):
    start w C C++(List.range i).flatMap (fun q=>line w C q S C)=grid w C S i:=by
  induction i with
  | zero=>simp [grid]
  | succ i ih=>rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,←List.append_assoc,ih,grid]

theorem public_rows (w C S:Term k) (v:Fin k→ℕ):(publicGrid w C S).rows v=grid (w.eval v) (C.eval v) (S.eval v) (S.eval v):=by
  simp only [publicGrid,Family.rows,initial_rows,line_rows,Term.lifted,Term.eval,extend,Fin.lastCases_last]
  exact grid_range ..

#print axioms public_rows
end Paper7.PermissionUniversalPascal
