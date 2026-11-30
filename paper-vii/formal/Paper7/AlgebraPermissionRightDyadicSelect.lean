import Paper7.AlgebraPermissionUniversalSchedule
import Paper7.PermissionBarePublicFormula
import Paper7.NativeOneHotParameter

/-! Read the schedule's next power of two through an actual finite
odd-divisor scan, and pass the selected value to any ordinary row
program while retaining the original memory. -/
namespace Paper7.PermissionRightDyadicSelect
open WordSimulation.Bitonic WordSimulation.Bitonic.PublicTrace
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter BooleanTree
open PermissionBarePublicFormula PermissionUniversalSchedule
def bound (G:Term k):=G.plus G
def test (G:Term k):Test (k+1):=.both (dyadicTest index) (.eq (G.up.minus index) (.constant 0))
def program (F:Family (k+1)) (G keep:Term k):Family k:=NativeOneHotParameter.code F (bound G) keep (formula (test G))

theorem selected (F:Family (k+1)) (G keep:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (s:ℕ)
    (lo:G.eval v≤2^s) (hi:2^s<2*G.eval v):
    ∀j:ℕ,j≤keep.eval v → rows 0 m ((program F G keep).rows v) j=rows 0 m (F.rows (extend v (2^s))) j:=by
  let K:=(NativeOneHotParameter.flagBase F (bound G) keep).eval v
  have enough:keep.eval v<K:=NativeFieldChoice.live_bound ..
  have cap:(bound G).eval v=2*G.eval v:=by change G.eval v+G.eval v=2*G.eval v;omega
  have one (u:ℕ) (hu:u<(bound G).eval v):(test G).holds (extend v u) ↔ u=2^s:=by
    change (dyadicTest index).holds (extend v u) ∧ (_:Test (k+1)).holds (extend v u) ↔ _
    rw [tested_width,index_value];change dyadic u ∧ G.up.eval (extend v u)-index.eval (extend v u)=0 ↔ _
    rw [Term.lifted,index_value,Nat.sub_eq_zero_iff_le];rw [cap] at hu
    have dyad:dyadic (2^s):=by rw [←slots_pow];exact dyadic_slots _
    exact ⟨fun ⟨d,l⟩=>unique_scale d dyad l hu lo hi,fun h=>h ▸ ⟨dyad,lo⟩⟩
  have hit:=NativeOneHotParameter.chosen F (bound G) keep (formula (test G)) v m (2^s) (cap ▸ hi)
    (fun u _=>(meaning (test G) _ m K).1) (fun u hu=>Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact (meaning _ _ m K).2.trans (one u hu)))
  exact fun j hj=>hit j (hj.trans_lt enough)

theorem half_fit (s h:ℕ):
    32*input s h≤2^(depth s h-1) ∧ 2^(depth s h-1)<2*(32*input s h):=by
  obtain ⟨positive,low,high⟩:=sizes s h
  have twice:2^(depth s h)=2^(depth s h-1)*2:=by rw [←pow_succ,show depth s h-1+1=depth s h by omega]
  omega

#print axioms selected
end Paper7.PermissionRightDyadicSelect
