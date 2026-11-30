import Paper7.AlgebraPermissionBridgeRing
import Paper7.AlgebraPermissionRepairSwitch

/-! The ordinary four-point pattern and both actual six-point patterns
satisfy the graph-only recognition theorem for every choice of live bits,
including blocks whose two permitted paths are both disabled. -/
namespace Paper7.PermissionBridgeFamilies
open Finset CycleCompletion PermissionBridgeReach PermissionBridgeCycles PermissionBridgeTerminal
open scoped Classical

variable {V B:Type} [Fintype V] [LinearOrder V] (root:V)

def fromPredicate (P:V→V→Prop) [DecidableRel P]:Graph V:=fun x y=>decide (P x y)

private theorem six (T:SixSwitch.Blocks B V) (G:Graph V) (dest:Fin 5→Bool→Fin 6)
    (local_:∀x y,G x y=true→(∀b (j:Fin 5),x=T.port (b,j.castSucc)→y=T.port (b,dest j false) ∨ y=T.port (b,dest j true)) ∧
       (SixSwitch.Other T x→y=T.tour x))
    (outside:∀x,SixSwitch.Other T x→G x (T.tour x)=true):evaluate G root=some (Nat.card (Cycles G)):=by
  apply PermissionBridgeRing.complete G root ⟨T.tour,T.spanning⟩ T.port T.next_in _ outside (by decide)
  intro x y yes
  by_cases h:SixSwitch.Other T x
  · exact Or.inr ((local_ x y yes).2 h)
  · simp only [SixSwitch.Other,not_forall,not_not] at h
    obtain ⟨b,j,eq⟩:=h
    rcases (local_ x y yes).1 b j eq with r|r
    · exact Or.inl ⟨b,j.castSucc,dest j false,eq,r⟩
    · exact Or.inl ⟨b,j.castSucc,dest j true,eq,r⟩

theorem ordinarySix (T:SixSwitch.Blocks B V)(b:B→Bool→Bool) :
    let G:=fromPredicate (SixSwitch.enabled T b)
    evaluate G root=some (Nat.card (Cycles G)):=by
  apply six root T _ SixSwitch.dest (fun _ _ arc=>(of_decide_eq_true arc).1)
  intro x out
  exact decide_eq_true ⟨⟨fun i j eq=>(out i j eq).elim,fun _=>rfl⟩,fun i β eq _=>(out i (SixSwitch.tail β) eq).elim⟩

theorem repairedSix (T:SixSwitch.Blocks B V)(b:B→Bool→Bool) :
    let G:=fromPredicate (PermissionRepairSwitch.enabled T b)
    evaluate G root=some (Nat.card (Cycles G)):=by
  apply six root T _ PermissionRepairSwitch.dest (fun _ _ arc=>(of_decide_eq_true arc).1)
  intro x out
  exact decide_eq_true ⟨⟨fun i j eq=>(out i j eq).elim,fun _=>rfl⟩,fun i β eq _=>(out i (PermissionRepairSwitch.tail β) eq).elim⟩

theorem four (T:HCSwitch.Blocks B V)(pick:B→Bool→Fin 3)(signal:B→Bool→Bool):
    let G:=fromPredicate (HCSwitch.enabled T pick signal)
    evaluate G root=some (Nat.card (Cycles G)):=by
  let G:=fromPredicate (HCSwitch.enabled T pick signal)
  apply PermissionBridgeRing.complete G root ⟨T.tour,T.spanning⟩ T.port T.next_in _ _ (by decide)
  · intro x y arc
    have h:=(show HCSwitch.enabled T pick signal x y from of_decide_eq_true arc).1
    by_cases o:HCSwitch.Other T x
    · exact Or.inr (h.2.2.2 o)
    · simp only [HCSwitch.Other,not_forall,not_and_or,not_not] at o
      obtain ⟨b,at0|at1|at2⟩:=o
      · rcases h.1 b at0 with e|e
        · exact Or.inl ⟨b,0,1,at0,e⟩
        · exact Or.inl ⟨b,0,2,at0,e⟩
      · rcases h.2.1 b at1 with e|e
        · exact Or.inl ⟨b,1,2,at1,e⟩
        · exact Or.inl ⟨b,1,3,at1,e⟩
      · rcases h.2.2.1 b at2 with e|e
        · exact Or.inl ⟨b,2,3,at2,e⟩
        · exact Or.inl ⟨b,2,1,at2,e⟩
  · intro x out
    have tails : ∀β (j:Fin 3),∃i:Fin 3,i.castSucc=(HCSwitch.localArc (β,j)).1:=by decide
    apply decide_eq_true
    refine ⟨⟨fun b eq=>(out b 0 eq).elim,fun b eq=>(out b 1 eq).elim,fun b eq=>(out b 2 eq).elim,fun _=>rfl⟩,?_⟩
    intro b β eq
    obtain ⟨i,which⟩:=tails β (pick b β)
    exact (out b i ((congrArg Prod.fst eq).trans (congrArg (HCSwitch.v T b) which.symm))).elim

#print axioms four
#print axioms ordinarySix
#print axioms repairedSix
end Paper7.PermissionBridgeFamilies
