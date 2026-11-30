import Paper7.NativeDfsPointFields
import Paper7.NativeDfsPhysicalFields
import Paper7.NativeFamilyGuardTemplate

/-! Compute the nominal precision and derivative count directly from
an original retained point and its actual parent geometry. This
interface does not identify different ceiling/floor root schedules. -/
namespace Paper7.NativeGeneralPoint
open NativeBinary NativeMesh NativeBudget FinitePrecision NativePole NativeHistogram
open NativeDfsSchedule.Point NativeDfsNetwork.Scan NativePhysicalSlots.File NativePhysicalSlots.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField Interpreter
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def dims (M a u p C t:ℕ):Fin 7→ℕ:=![M,2^a,a,u,p,C,t]
def allowance:Term 7:=(NativeFamilyGuard.parameters 7).plus (.constant 2)
def grid:Family 7:=PermissionExposedPublicPowers.family (.constant 0) allowance
def cap:Term 7:=PermissionExposedPublicPowers.top (.constant 0) allowance
def level_:Cell 7:=levelOf (.constant 0) allowance (input (.var 6)) (input (.var 1))
def stride:Cell 7:=(input (.var 1)).quot (power (.constant 0) allowance level_)
def height_:Cell 7:=((((input (.constant 3)).mul (input (.var 0))).add (input (.var 3))).sub (input (.constant 1))).quot (input (.var 3))
def count_:Cell 7:=height_.mul ((input (.var 3)).sub level_)
def width:Cell 7:=
  ((input (.var 4)).add (((input (.constant 8)).mul height_).mul stride)).add
    (((input (.constant 8)).mul (input (.var 0))).mul ((input (.var 2)).add (input (.constant 1))))
def fields:Fin 11→Cell 7:=![input (.var 0),input (.var 1),input (.var 2),input (.var 3),height_,
  input (.var 4),input (.var 5),input (.var 6),input (.constant 0),count_,width]
def output (M p C:ℕ) (t:Points a u):Fin 11→ℕ:=
  ![M,2^a,a,u,height M u,p,C,t.val.val,0,count (height M u) t,p+extra M t]
def limit:Term 7:=addLimits fields

attribute [local irreducible] power levelOf level_ stride height_ count_ width

theorem values_of_grid (M a u p C:ℕ) (t:Points a u) (m:ℤ→Bool) (cp:ℕ)
    (g:Powers m 0 (allowance.eval (dims M a u p C t.val.val)) cp):
    ∀j,Exact (fields j) (dims M a u p C t.val.val) m cp (output M p C t j):=by
  let v:=dims M a u p C t.val.val
  let U:=allowance.eval v
  have bound (j:Fin 7):v j<U:=by
    have val:=NativeFamilyGuard.parameters_bound v j
    change v j<(NativeFamilyGuard.parameters 7).eval v+2
    omega
  let lev:=level (NativePackets.origin a) t.val
  have lev_le:lev≤a:=by
    have yes:=level_lt t.property.1.symm
    change lev<a+1 at yes
    omega
  have power_bound:2^lev≤U:=(Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lev_le).trans (bound 1).le
  have center:(NativePackets.origin a).val=2^a:=ZMod.val_natCast_of_lt (by
    rw [pow_succ]
    have:=Nat.two_pow_pos a
    omega)
  have cn (n:ℕ):Exact (input (.constant n)) v m cp n:=entered ..
  have en (j:Fin 7):Exact (input (.var j)) v m cp (v j):=entered ..
  have lev_:Exact level_ v m cp lev:=by
    unfold level_
    have mid:Exact (input (Term.var (k:=7) 1)) v m cp (NativePackets.origin a).val:=by
      rw [center]
      exact en 1
    exact true_level (.constant 0) allowance (input (.var 6)) (input (.var 1))
      v m cp (NativePackets.origin a) t.val t.property.1 g (en 6) mid power_bound
  have st:Exact stride v m cp (scale t):=by
    unfold stride
    exact (en 1).div (power_of _ _ _ _ _ _ _ g lev_ power_bound) (Nat.two_pow_pos lev)
  have up:0<u:=(Nat.zero_le _).trans_lt t.property.2
  have he:Exact height_ v m cp (height M u):=by
    unfold height_
    exact ((((cn 3).times (en 0)).plus (en 3)).minus (cn 1)).div (en 3) up
  have co:Exact count_ v m cp (count (height M u) t):=by
    unfold count_
    exact he.times ((en 3).minus lev_)
  have wi:Exact width v m cp (p+extra M t):=by
    unfold width
    rw [extra,←Nat.add_assoc]
    exact ((en 4).plus (((cn 8).times he).times st)).plus (((cn 8).times (en 0)).times ((en 2).plus (cn 1)))
  intro j
  fin_cases j <;> first | exact en _ | exact he | exact cn 0 | exact co | exact wi

theorem values (M a u p C:ℕ) (t:Points a u) (ram:ℤ→Bool):
    let v:=dims M a u p C t.val.val
    let m:=rows 0 ram (grid.rows v)
    ∀j,Exact (fields j) v m (cap.eval v) (output M p C t j):=
  values_of_grid M a u p C t _ _ (power_grid (.constant 0) allowance _ ram).1

theorem ordinary:∃D:Decider,∃o:Fin D.k,∃F:Input→Input,∃A e:ℕ,
    PrintsWithin D o F (fun n=>A*(n+1)^e) ∧
    ∀M a u p C,∀t:Points a u,
      F (RawFamily.binarySource (by decide:7≤252) (dims M a u p C t.val.val) [])=
        RawFamily.binarySource (by decide:11≤252) (output M p C t) []:=by
  obtain ⟨D,o,F,A,e,clock,printed⟩:=physical (by decide:7≤252) grid
    (fieldFrame (by decide:11≤252) fields skip_) limit cap
  refine ⟨D,o,F,A,e,clock,?_⟩
  intro M a u p C t
  let v:=dims M a u p C t.val.val
  let m:=rows 0 (memory []) (grid.rows v)
  have data:=values M a u p C t (memory [])
  have fit (j:Fin 11):output M p C t j<limit.eval v:=(data j).1.trans_le (within fields v j)
  have words:=field_frame (by decide:11≤252) fields skip_ (limit.eval v) v m (cap.eval v)
    (output M p C t) data fit
  rw [skipped] at words
  exact (Fields.word_bits _).symm.trans ((congrArg Fields.word
    ((printed v [] ((Nat.zero_le _).trans_lt (fit 0))).trans words)).trans (Fields.word_bits _))

end Paper7.NativeGeneralPoint
#print axioms Paper7.NativeGeneralPoint.ordinary
