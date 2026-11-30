import Paper7.AlgebraPermissionBalancedFour

/-! For two *specified* distinct nonloop arcs, including reversals and
single-endpoint intersections, four available vertices suffice to put
both arcs in the original six-edge switch. -/
namespace Paper7.PermissionFourIntersections
open Finset HCSwitch
variable {V:Type} [DecidableEq V]

def uses (seat:Fin 4→V) (u v:V):Prop:=∃h:Bool×Fin 3,seat (localArc h).1=u ∧ seat (localArc h).2=v
instance (seat:Fin 4→V) (u v:V):Decidable (uses seat u v):=inferInstanceAs (Decidable (∃h:Bool×Fin 3,seat (localArc h).1=u ∧ seat (localArc h).2=v))

set_option maxRecDepth 60000 in
set_option maxHeartbeats 6000000 in
theorem patterns : ∀ i j k l:Fin 4,i≠j→k≠l→(i,j)≠(k,l)→
    ∃f:Fin 4→Fin 4, Function.Injective f ∧ uses f i j ∧ uses f k l:=by decide

theorem place (A:Finset V)(room:4≤A.card)(i j k l:V)(hi:i∈A)(hj:j∈A)(hk:k∈A)(hl:l∈A)
    (ij:i≠j)(kl:k≠l)(different:(i,j)≠(k,l)):
    ∃seat:Fin 4↪V,(∀x,seat x∈A) ∧ uses seat i j ∧ uses seat k l:=by
  let E:Finset V:={i,j,k,l}
  have inA:E⊆A:=by
    intro x hx
    simp only [E,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have size:E.card≤4:=by
    have h:=card_insert_le i ({j,k,l}:Finset V);have h':=card_insert_le j ({k,l}:Finset V)
    have h'':=card_insert_le k ({l}:Finset V)
    simp only [card_singleton] at h'';dsimp only [E];omega
  obtain ⟨U,inU,fromU,four⟩:=exists_subsuperset_card_eq inA size room
  let e:U≃Fin 4:=Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using four)
  let a:U:=⟨i,inU (by simp [E])⟩;let b:U:=⟨j,inU (by simp [E])⟩
  let c:U:=⟨k,inU (by simp [E])⟩;let d:U:=⟨l,inU (by simp [E])⟩
  have ab:e a≠e b:=e.injective.ne (fun eq=>ij (congrArg Subtype.val eq))
  have cd:e c≠e d:=e.injective.ne (fun eq=>kl (congrArg Subtype.val eq))
  have diff:(e a,e b)≠(e c,e d):=fun eq=>different (Prod.ext (congrArg Subtype.val (e.injective (congrArg Prod.fst eq)))
    (congrArg Subtype.val (e.injective (congrArg Prod.snd eq))))
  obtain ⟨f,inj,⟨p,ip,jp⟩,⟨q,kq,lq⟩⟩:=patterns (e a) (e b) (e c) (e d) ab cd diff
  let seat:Fin 4↪V:=⟨fun z=>(e.symm (f z)).val,Subtype.val_injective.comp (e.symm.injective.comp inj)⟩
  have pull (t:Fin 4)(x:U)(law:f t=e x):seat t=x.val:=by simp [seat,law]
  exact ⟨seat,fun x=>fromU (e.symm (f x)).property,⟨p,pull _ a ip,pull _ b jp⟩,⟨q,pull _ c kq,pull _ d lq⟩⟩

#print axioms patterns
#print axioms place
end Paper7.PermissionFourIntersections
