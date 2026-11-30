import Paper7.AlgebraPermissionBridgeReach
import Paper7.AlgebraPermissionPathRelabel

/-! Safe zero and forced-candidate decisions use the original directed
arc deletion. Deleting both directions is used only for an undirected
bridge test after the directed deletion. -/
namespace Paper7.PermissionBridgeCycles
open Finset CycleCompletion PermissionBridgeReach PermissionPathRelabel
open scoped Classical

variable {V:Type} [Fintype V] [DecidableEq V] (G:Graph V)
abbrev Cycles := {f:Spanning V // ∀x,G x (f.val x)=true}

variable (S:Finset V)

theorem crosses (p:Spanning V) (a b:V) (ha:a∈S)(hb:b∉S):
    (∃x∈S,p.val x∉S) ∧ ∃y∉S,p.val y∈S:=by
  have n:S≠univ:=fun e=>hb (e ▸ mem_univ b)
  have m:Sᶜ≠univ:=fun e=>mem_compl.mp (show a∈Sᶜ from e ▸ mem_univ a) ha
  obtain ⟨x,hx,out⟩:=PermissionCoreOrbit.escape p S ⟨a,ha⟩ n
  obtain ⟨y,hy,ins⟩:=PermissionCoreOrbit.escape p Sᶜ ⟨b,mem_compl.mpr hb⟩ m
  exact ⟨⟨x,hx,out⟩,y,mem_compl.mp hy,by simpa only [mem_compl,not_not] using ins⟩

theorem disconnected (a b:V) (out:b∉component (shadow G) a) : IsEmpty (Cycles G):=by
  refine ⟨fun p=>?_⟩
  obtain ⟨⟨x,hx,no⟩,_⟩:=crosses (component (shadow G) a) p.val a b (root _ _) out
  exact Bool.noConfusion ((p.property x).symm.trans (separate G a hx no).1)

omit [Fintype V] in
theorem old_arc (u v x y:V) (h:G x y=true) (z:delete G u v x y=false) : x=u ∧ y=v:=by
  simpa [delete,h] using z

theorem cut_disconnected (u v a b:V) (out:b∉component (shadow (delete G u v)) a) : IsEmpty (Cycles G):=by
  refine ⟨fun p=>?_⟩
  let D:=delete G u v
  let T:=component (shadow D) a
  obtain ⟨⟨x,hx,xo⟩,y,yo,hy⟩:=crosses T p.val a b (root _ _) out
  have xeq:=old_arc G u v x (p.val.val x) (p.property x) (separate D a hx xo).1
  have yeq:=old_arc G u v y (p.val.val y) (p.property y) (separate D a hy yo).2
  exact yo ((xeq.1.trans yeq.1.symm) ▸ hx)

def side (j k:V):Finset V:=component (removePair (shadow G) j k) j

def isBridge (j k:V):Bool:=shadow G j k && decide (k∉side G j k)

theorem cross_pair (j k:V) {x y:V} (hx:x∈side G j k) (hy:y∉side G j k) (h:shadow G x y=true) :
    (x=j ∧ y=k) ∨ (x=k ∧ y=j) := by
  by_contra bad
  have live:removePair (shadow G) j k x y=true:=by simp [removePair,h,bad]
  exact hy (closed _ _ hx live)

theorem no_cycle (large:3≤Fintype.card V) (j k:V)(bridge:isBridge G j k=true): IsEmpty (Cycles G) := by
  simp only [isBridge,Bool.and_eq_true,decide_eq_true_eq] at bridge
  have away:k∉side G j k:=bridge.2
  have start:j∈side G j k:=root _ _
  refine ⟨fun p=>?_⟩
  obtain ⟨⟨x,hx,xo⟩,y,yo,hy⟩:=crosses (side G j k) p.val j k start away
  have forward:=cross_pair G j k hx xo (by simp [shadow,p.property x])
  have back:=cross_pair G j k hy yo (by simp [shadow,p.property y])
  have xx:=forward.resolve_right (fun q=>away (q.1 ▸ hx))
  have yy:=back.resolve_right (fun q=>away (q.1 ▸ hy))
  have S:p.val.val j=k:=xx.1 ▸ xx.2
  have T:p.val.val k=j:=yy.2 ▸ yy.1
  have cyc:p.val.val.IsCycleOn (univ:Finset V):=by simpa using p.val.property
  have divides:= (cyc.pow_apply_eq (mem_univ j) (n:=2)).mp (by rw [pow_two,Equiv.Perm.mul_apply,S,T])
  rw [card_univ] at divides
  have bound:=Nat.le_of_dvd (by decide:0<2) divides
  omega

theorem forced (large:3≤Fintype.card V) (u v j k:V) (bridge:isBridge (delete G u v) j k=true) (p:Cycles G):p.val.val u=v:=by
  by_contra ne
  apply (no_cycle (delete G u v) large j k bridge).false
  exact ⟨p.val,fun x=>by
    have diff:¬(x=u ∧ p.val.val x=v):=fun e=>ne (e.1 ▸ e.2)
    simp [delete,p.property x,diff]⟩

noncomputable def cut (large:3≤Fintype.card V) (u v j k:V) (arc:G u v=true) (bridge:isBridge (delete G u v) j k=true) :
    Cycles G≃Endpoints (fun x y=>delete G u v x y=true) v u where
  toFun p:=⟨p.val,forced G large u v j k bridge p,fun x h=>by simp [delete,p.property x,h]⟩
  invFun p:=⟨p.val,fun x=>by by_cases eq:x=u
                             · subst x;rw [p.property.1];exact arc
                             · simpa [delete,eq] using p.property.2 x eq⟩
  left_inv _:=rfl
  right_inv _:=rfl

#print axioms cut_disconnected
#print axioms no_cycle
#print axioms cut
end Paper7.PermissionBridgeCycles
