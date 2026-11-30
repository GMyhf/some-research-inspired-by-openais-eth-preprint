import Paper7.NativeDfsScheduleLoop
import Paper7.NativeDfsChildHeader

/-! The sole numerical inputs to this schedule are the original edge
and vertex counts, root size and degree, current depth, requested
coordinate and group. The cell array is initialized from the bare file. -/
namespace Paper7.NativeDfsSchedule
open NativeBinary NativePhysicalSlots.File NativeGraphTrial NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Flat BooleanTree Interpreter
open PermissionBareRecordRelation PermissionBarePhysicalField PermissionExposedPublicPowers

def dims (E V W s δ depth d g:ℕ):Fin 8→ℕ:=![E,V,W,s,δ,depth,d,g]
def sourceBudget:Term 8:=((NativeFamilyGuard.parameters 8).plus (.constant 128)).plus
  ((Term.var 0).times (((Term.var 1).plus (.var 2)).plus (.constant 2)))
def origin:Term 8:=top sourceBudget sourceBudget
def lastRow:Term 8:=startAt origin (.var 3) (plus1 (plus1 (.var 5)))
def computed:Family 8:=.seq (family sourceBudget sourceBudget)
  (program origin (.var 3) sourceBudget sourceBudget (.var 3) (.var 4) (plus1 (.var 5)))
def levelCell (e:Term 8):PermissionBarePhysicalField.Field 8:=readLine (startAt origin (.var 3) e) (.var 3)
def exponentCell (e:Term 8):PermissionBarePhysicalField.Field 8:=readLine ((startAt origin (.var 3) e).plus (plus1 (.var 3))) (.var 3)

theorem span (v:Fin 8→ℕ):sourceBudget.eval v=(NativeFamilyGuard.parameters 8).eval v+128+v 0*(v 1+v 2+2):=by
  simp only [sourceBudget,Term.plus,Term.eval,Bin.eval,Term.times_value]

theorem enough (v:Fin 8→ℕ) (i:Fin 8):v i<sourceBudget.eval v:=by
  rw [span];have h:=NativeFamilyGuard.parameters_bound v i;omega

theorem bank (v:Fin 8→ℕ) (m:ℤ→Bool) (pos:0<v 4) (live:v 4≤v 3):
    let U:=sourceBudget.eval v;let cap:=lastRow.eval v;let out:=rows 0 m (computed.rows v);let lam:=(v 3/v 4).log2
    agree U out m ∧ Powers out U U cap ∧
      ∀e:Term 8,e.eval v≤v 5+1→Exact (levelCell e) v out cap (NativePrinted.levels lam (e.eval v)) ∧
        Exact (exponentCell e) v out cap (NativePrinted.exponent lam (e.eval v)):=by
  let U:=sourceBudget.eval v;let B:=origin.eval v;let N:=v 3;let cap:=lastRow.eval v
  let lam:=(v 3/v 4).log2;let m0:=rows 0 m ((family sourceBudget sourceBudget).rows v)
  let steps:=program origin (.var 3) sourceBudget sourceBudget (.var 3) (.var 4) (plus1 (.var 5))
  let out:=rows 0 m0 (steps.rows v)
  obtain ⟨grid,pr⟩:=power_grid sourceBudget sourceBudget v m
  have boot:=built origin (.var 3) sourceBudget sourceBudget (.var 3) (.var 4) (plus1 (.var 5)) v m0 grid pos live (enough v 3).le le_rfl
  have hlim:lam≤N:=(Nat.log2_le_self _).trans (Nat.div_le_self ..)
  have zero:U≤B:=by
    have h:= (grid 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1
    simpa only [site,Cuboid.index,Nat.zero_mul,Nat.add_zero] using h.le
  have end_:cap=at_ B N ((v 5+1)+1):=place .. 
  have top_:B≤cap:=end_ ▸ Nat.le_add_right ..
  have data:agree U out m:=fun i hi=>(boot.1 i (hi.trans_le zero)).trans (pr i hi)
  have eq:rows 0 m (computed.rows v)=out:=rows_append _ _ _
  dsimp only;rw [eq]
  refine ⟨data,?_,?_⟩
  · intro i hi j hj;obtain ⟨h,val⟩:=grid i hi j hj;exact ⟨h.trans_le top_,(boot.1 _ h).trans val⟩
  · intro e hi;let i:=e.eval v;let slot:=at_ B N i
    have old:=boot.2 i hi
    have ptr:(startAt origin (.var 3) e).eval v=slot:=place ..
    have right:((startAt origin (.var 3) e).plus (plus1 (.var 3))).eval v=slot+(N+1):=by
      change (startAt origin (.var 3) e).eval v+(N+1)=_;rw [ptr]
    have limit_:slot≤at_ B N (v 5+1):=Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _
    have finish:cap=at_ B N (v 5+1)+(N+1)*2:=end_.trans (after ..)
    exact ⟨reading _ _ _ _ _ _ ((Nat.div_le_self ..).trans hlim) (by rw [ptr];change slot+N<cap;omega) (ptr ▸ old.1),
      reading _ _ _ _ _ _ ((NativePrinted.exponent_bound ..).trans hlim) (by rw [right];change slot+(N+1)+N<cap;omega) (right ▸ old.2)⟩

end Paper7.NativeDfsSchedule
#print axioms Paper7.NativeDfsSchedule.bank
