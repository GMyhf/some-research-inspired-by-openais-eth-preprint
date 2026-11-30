import Paper7.AlgebraPermissionExposedSliceFile
import Paper7.NativeBinaryCompareTemplate
import Paper7.NativeBinarySubtractTemplate
import Paper7.NativeDfsFileOperations

/-! Real fixed-width comparison and modular subtraction for the compact
support-rank decoder. The rank and branch threshold never become unary. -/
namespace SharpETH.Compact.NativeRankGuards
open Paper7 NativeDfsControl.Files NativeBinary FinitePrecision
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

abbrev W := List Bool
structure Job where
  p : Nat
  x : Word p
  y : Word p

def Job.pay (j : Job) : W := encode j.p j.x ++ encode j.p j.y
def Job.src (j : Job) : W := pair (tally j.p) (pair (encode j.p j.x) (encode j.p j.y))
def Job.less (j : Job) : W := [decide (j.x.val < j.y.val)]
def Job.sub (j : Job) : W := encode j.p (j.x-j.y)

private theorem operands (j : Job) :
    view (memory j.pay) 0 j.p = BitStream.low j.p j.x.val [] ∧
    view (memory j.pay) j.p j.p = BitStream.low j.p j.y.val [] := by
  have h := view_split _ 0 (encode j.p j.x) (encode j.p j.y) (memory_view j.pay)
  rw [encode_length,encode_length,Nat.zero_add] at h
  exact h

def w : Term 1 := .var 0
def two : Term 1 := w.plus w
def three : Term 1 := two.plus w
def four : Term 1 := three.plus w

def lessKernel : Family 1 := lessTemplate w (.constant 0) w two

def subKernel : Family 1 := subTemplate w (.constant 0) w two four

theorem less_sweep (j : Job) :
    view (rows 0 (memory j.pay) (lessKernel.rows (fun _=>j.p)))
      (two.eval (fun _=>j.p)) 1 = j.less := by
  obtain ⟨hx,hy⟩ := operands j
  rw [lessKernel,less_template]
  change view (rows 0 (memory j.pay) (lessRows j.p 0 j.p (j.p+j.p))) (j.p+j.p) 1 = _
  rw [view_ofFn]
  simp only [List.ofFn_succ,List.ofFn_zero,Fin.val_zero,Nat.add_zero]
  rw [less_value _ _ _ _ _ _ _ (by omega) le_rfl j.x.val_lt j.y.val_lt hx hy]
  rfl

theorem sub_sweep (j : Job) :
    view (rows 0 (memory j.pay) (subKernel.rows (fun _=>j.p)))
      (three.eval (fun _=>j.p)) j.p = j.sub := by
  obtain ⟨hx,hy⟩ := operands j
  rw [subKernel,sub_template]
  change view (rows 0 (memory j.pay) (subRows j.p 0 j.p (j.p+j.p)
    (j.p+j.p+j.p+j.p))) (j.p+j.p+j.p) j.p = _
  rw [sub_value _ _ _ _ _ _ _ _ (by omega) le_rfl (by omega) j.y.val_lt hx hy]
  exact (encode_sub j.x j.y).symm

private theorem printed (F : Family 1) (a width : Term 1) (out : Job→W)
    (sem : ∀ j, view (rows 0 (memory j.pay) (F.rows (fun _=>j.p)))
      (a.eval (fun _=>j.p)) (width.eval (fun _=>j.p)) = out j) : Prints Job.src out := by
  obtain ⟨D,o,f,A,e,clk,result⟩ :=
    PermissionExposedSliceFile.ordinary F (by decide:1≤252) a width
  let dims := fun j : Job => (fun _ : Fin 1 => j.p)
  have ticks (i : Fin 1) : Prints Job.src (fun j => tally (dims j i)) := (copy Job.src).first
  have data : Prints Job.src Job.pay :=
    (copy Job.src).second.first.append (copy Job.src).second.second
  have request := frame Job.src (by decide:1≤252) dims Job.pay ticks data
  apply request.raw clk
  intro j
  exact (result _ _).trans (sem j)

theorem less_printed : Prints Job.src Job.less :=
  printed lessKernel two (.constant 1) _ less_sweep

theorem sub_printed : Prints Job.src Job.sub :=
  printed subKernel three w _ sub_sweep

theorem sub_not_wrap (j : Job) (h : j.y.val ≤ j.x.val) :
    j.sub = BitStream.low j.p (j.x.val-j.y.val) [] := by
  unfold Job.sub
  rw [encode_sub]
  have hv := j.y.val_lt
  have e : j.x.val+(2^j.p-1-j.y.val)+1 = (j.x.val-j.y.val)+2^j.p := by omega
  rw [e, ← low_mod, Nat.add_mod_right,low_mod]

def Job.step (j : Job) : W := pair j.less
  (if j.x.val < j.y.val then encode j.p j.x else j.sub)

theorem step_printed : Prints Job.src Job.step := by
  have left : Prints Job.src (fun a => encode a.p a.x) := by
    exact (copy Job.src).second.first
  have flag := less_printed.then_ (substitute Job.less (fun b => if b then [] else [false]))
  apply (less_printed.both (flag.ifEmpty left sub_printed)).congr
  intro a
  by_cases h : a.x.val < a.y.val <;> simp [Job.less,Job.step,h]
#print axioms less_sweep
#print axioms sub_sweep
#print axioms less_printed
#print axioms sub_printed
#print axioms sub_not_wrap
#print axioms step_printed
end SharpETH.Compact.NativeRankGuards
