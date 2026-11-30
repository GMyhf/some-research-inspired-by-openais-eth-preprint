import Paper7.NativeDfsPointFields

namespace Paper7.NativeDfsSchedule.Point
open FinitePrecision NativePole NativeHistogram NativeGraphTable NativePhysicalSlots.File NativeMesh
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBarePhysicalField PermissionBareRecordRelation

def K:Cell 8:=power sourceBudget sourceBudget (exponentCell (.var 5))
def I:Cell 8:=levelOf sourceBudget sourceBudget (input (.var 6)) K
def stride:Cell 8:=K.quot (power sourceBudget sourceBudget I)
def H:Cell 8:=let u:=levelCell (.var 5);((((input (.constant 3)).mul (input (.var 0))).add u).sub (input (.constant 1))).quot u
def multiplicity:Cell 8:=H.mul ((levelCell (.var 5)).sub I)
def childWidth:Cell 8:=let eight:=input (.constant 8);let one:=input (.constant 1)
  ((input (.var 7)).add ((eight.mul H).mul stride)).add ((eight.mul (input (.var 0))).mul ((exponentCell (.var 5)).add one))
def probes:Cell 8:=(input (.constant 1)).add ((input (.var 0)).mul (((input (.constant 2)).mul K).sub (input (.constant 1))))

def registers:Fin 8→Cell 8:=![levelCell (.var 5),exponentCell (.var 5),K,I,stride,H,multiplicity,childWidth]
def answers (m p:ℕ) (t:Points a u):Fin 8→ℕ:=![u,a,2^a,level (NativePackets.origin a) t.val,NativeBudget.scale t,
    height m u,count (height m u) t,p+NativeBudget.extra m t]

attribute [local irreducible] power levelOf H K I stride childWidth multiplicity probes

theorem values (v:Fin 8→ℕ) (ram:ℤ→Bool) (pos:0<v 4) (live:v 4≤v 3) (active:NativePrinted.leafThreshold (v 3) (v 3/v 4).log2<v 0)
    (large:0<(v 3/v 4).log2) (t:Points (NativePrinted.exponent (v 3/v 4).log2 (v 5)) (NativePrinted.levels (v 3/v 4).log2 (v 5)))
    (at_:v 6=t.val.val):
    let m:=Interpreter.rows 0 ram (computed.rows v);let cap:=lastRow.eval v
    (∀i,Exact (registers i) v m cap (answers (v 0) (v 7) t i)) ∧
      Exact probes v m cap (1+v 0*(2*2^(NativePrinted.exponent (v 3/v 4).log2 (v 5))-1)):=by
  let lam:=(v 3/v 4).log2;let a:=NativePrinted.exponent lam (v 5);let u:=NativePrinted.levels lam (v 5)
  let m:=Interpreter.rows 0 ram (computed.rows v);let cap:=lastRow.eval v;let i:=level (NativePackets.origin a) t.val
  obtain ⟨_,grid,rows_⟩:=bank v ram pos live
  obtain ⟨hu,ha⟩:=rows_ (.var 5) (by change v 5≤v 5+1;omega)
  have wa:2^a≤sourceBudget.eval v:=(active_grid (v 3) (v 4) (v 5) (v 0) large active).2.2.trans (enough v 0).le
  have below:i≤a:=by have h:=level_lt t.property.1.symm;change i<a+1 at h;omega
  have wi:2^i≤sourceBudget.eval v:=(Nat.pow_le_pow_right (by decide:0<(2:ℕ)) below).trans wa
  have center : (NativePackets.origin a).val=2^a:=ZMod.val_natCast_of_lt (by rw [pow_succ];have h:=Nat.two_pow_pos a;omega)
  have hk:Exact K v m cap (2^a):=by unfold K;exact power_of _ _ _ _ _ _ _ grid ha wa
  have hi:Exact I v m cap i:=by
    unfold I;apply true_level _ _ _ _ _ _ _ (NativePackets.origin a) t.val t.property.1 grid
    · exact at_ ▸ entered (.var 6) v m cap
    · rw [center];exact hk
    · exact wi
  have hd:Exact stride v m cap (NativeBudget.scale t):=by
    unfold stride;exact hk.div (power_of _ _ _ _ _ _ _ grid hi wi) (Nat.two_pow_pos i)
  have huPos:0<u:=(Nat.zero_le _).trans_lt t.property.2
  have c (n:ℕ):Exact (input (.constant n)) v m cap n:=entered ..
  have e (j:Fin 8):Exact (input (.var j)) v m cap (v j):=entered ..
  have h:Exact H v m cap (height (v 0) u):=by unfold H;exact ((((c 3).times (e 0)).plus hu).minus (c 1)).div hu huPos
  have n:Exact multiplicity v m cap (count (height (v 0) u) t):=by unfold multiplicity;exact h.times (hu.minus hi)
  have p:Exact childWidth v m cap (v 7+NativeBudget.extra (v 0) t):=by
    unfold childWidth;rw [NativeBudget.extra,←Nat.add_assoc];exact ((e 7).plus (((c 8).times h).times hd)).plus (((c 8).times (e 0)).times (ha.plus (c 1)))
  dsimp only;constructor
  · intro j;fin_cases j <;>first | exact hu | exact ha | exact hk | exact hi | exact hd | exact h | exact n | exact p
  · unfold probes;exact (c 1).plus ((e 0).times (((c 2).times hk).minus (c 1)))
end Paper7.NativeDfsSchedule.Point
#print axioms Paper7.NativeDfsSchedule.Point.values
