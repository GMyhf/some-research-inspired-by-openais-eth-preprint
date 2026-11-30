import Paper7.AlgebraPermissionBridgeCycles
import Paper7.AlgebraTourMarginals

/-! Finite, decidable permutation enumeration handles tiny directed
components. The tests use the computed successive powers of a candidate,
without a guessed spanning certificate. -/
namespace Paper7.PermissionBridgeBrute
open Finset Equiv CycleCompletion PermissionBridgeReach PermissionBridgeCycles PermissionPathRelabel

variable {V:Type} [Fintype V] [DecidableEq V] (G:Graph V) (a d:V)

def spanBit (p:Perm V) (a:V):Bool:=decide (∀x:V,∃i:Fin (Fintype.card V),(p^i.val) a=x)

theorem spans (p:Perm V):spanBit p a=true ↔ p.IsCycleOn Set.univ:=by
  rw [spanBit,decide_eq_true_eq]
  constructor
  · intro h
    have root(x:V):p.SameCycle a x:=by
      obtain ⟨i,eq⟩:=h x
      exact ⟨(i.val:ℤ),by simpa only [zpow_natCast] using eq⟩
    exact ⟨p.bijective.bijOn_univ,fun x _ y _=>(root x).symm.trans (root y)⟩
  · intro h x
    exact ⟨⟨HamiltonianClock.position p a h x,HamiltonianClock.position_lt p a h x⟩,HamiltonianClock.orbit_position p a h x⟩

def paths:Finset (Perm V):=univ.filter (fun p=>spanBit p a=true ∧ p d=a ∧ ∀x,x≠d→G x (p x)=true)

def tours:Finset (Perm V):=univ.filter (fun p=>spanBit p a=true ∧ ∀x,G x (p x)=true)

theorem path_iff (p:Perm V):p∈paths G a d ↔ p.IsCycleOn Set.univ ∧ p d=a ∧ ∀x,x≠d→G x (p x)=true := by
  simp [paths,spans]

theorem tour_iff (p:Perm V):p∈tours G a ↔ p.IsCycleOn Set.univ ∧ ∀x,G x (p x)=true := by
  simp [tours,spans]

def pathEquiv : (paths G a d)≃Endpoints (fun x y=>G x y=true) a d where
  toFun p:=⟨⟨p.val,((path_iff G a d p.val).mp p.property).1⟩,((path_iff G a d p.val).mp p.property).2⟩
  invFun p:=⟨p.val.val,(path_iff G a d p.val.val).mpr ⟨p.val.property,p.property⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl

def tourEquiv : (tours G a)≃Cycles G where
  toFun p:=⟨⟨p.val,((tour_iff G a p.val).mp p.property).1⟩,((tour_iff G a p.val).mp p.property).2⟩
  invFun p:=⟨p.val.val,(tour_iff G a _).mpr ⟨p.val.property,p.property⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem path_count: (paths G a d).card=Nat.card (Endpoints (fun x y=>G x y=true) a d):=by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr (pathEquiv G a d)

theorem cycle_count: (tours G a).card=Nat.card (Cycles G):=by
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr (tourEquiv G a)

theorem size (tiny:Fintype.card V≤6): (univ:Finset (Perm V)).card≤720:=by
  rw [card_univ,Fintype.card_perm];exact (Nat.factorial_le tiny).trans (by decide)

#print axioms path_count
#print axioms cycle_count
#print axioms size
end Paper7.PermissionBridgeBrute
