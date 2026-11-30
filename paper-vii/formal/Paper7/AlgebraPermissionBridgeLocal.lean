import Paper7.AlgebraPermissionBridgeBrute

/-! The graph-only terminal tests a complete internal path block from
its adjacency bits. Its exact local contribution is the factorial of the
number of internal vertices. Unknown large blocks return none. -/
namespace Paper7.PermissionBridgeLocal
open Finset Equiv CycleCompletion PermissionBridgeReach PermissionBridgeBrute PermissionPathRelabel

variable {V:Type} [Fintype V] [DecidableEq V] (G:Graph V) (a d:V)

def complete : Bool:=decide (∀x y:V,x≠d→y≠a→x≠y→(x≠a ∨ y≠d)→G x y=true)

theorem factorial (ad:a≠d) (large:3≤Fintype.card V) (full:complete G a d=true):
    Nat.card (Endpoints (fun x y=>G x y=true) a d)=(Fintype.card V-2).factorial := by
  classical
  let arc:PermissionSecretTour.Arc V:=⟨(d,a),ad.symm⟩
  letI := Fintype.one_lt_card_iff_nontrivial.mp (show 1<Fintype.card V by omega)
  have value:=of_decide_eq_true full
  have all(p:Spanning V)(h:p.val d=a)(x:V)(ne:x≠d):G x (p.val x)=true:=by
    have no:p.val x≠a:=fun z=>ne (p.val.injective (z.trans h.symm))
    apply value x (p.val x) ne no (p.property.apply_ne Set.nontrivial_univ (Set.mem_univ x)).symm
    by_cases eq:x=a
    · right;subst x;intro cyc
      have long:p.val.IsCycleOn (univ:Finset V):=by simpa using p.property
      have dvd:= (long.pow_apply_eq (mem_univ a) (n:=2)).mp (by rw [pow_two,Equiv.Perm.mul_apply,cyc,h])
      rw [card_univ] at dvd;have := Nat.le_of_dvd (by decide:0<2) dvd;omega
    · exact Or.inl eq
  let E:Endpoints (fun x y=>G x y=true) a d≃{p:Spanning V // PermissionSecretTour.hit p arc}:=
    {toFun:=fun p=>⟨p.val,p.property.1⟩,invFun:=fun p=>⟨p.val,p.property,all p.val p.property⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  exact (Nat.card_congr E).trans ((Nat.card_eq_fintype_card).trans (TourMarginals.single_count (by omega) arc))

omit [DecidableEq V] in
theorem same : Nat.card (Endpoints (fun x y=>G x y=true) a a)=if Fintype.card V=1 then 1 else 0 := by
  by_cases size:Fintype.card V=1
  · have single:=Fintype.card_le_one_iff_subsingleton.mp size.le
    letI:=single
    let p:Endpoints (fun x y=>G x y=true) a a:=⟨⟨Equiv.refl _,Equiv.Perm.isCycleOn_of_subsingleton _ _⟩,rfl,
      fun x ne=>(ne (Subsingleton.elim x a)).elim⟩
    letI : Unique (Endpoints (fun x y=>G x y=true) a a):=⟨⟨p⟩,fun _=>Subsingleton.elim _ _⟩
    simp [size]
  · letI:=Fintype.one_lt_card_iff_nontrivial.mp (show 1<Fintype.card V by have h:=Fintype.card_pos_iff.mpr ⟨a⟩;omega)
    letI : IsEmpty (Endpoints (fun x y=>G x y=true) a a):=⟨fun p=>p.val.property.apply_ne Set.nontrivial_univ (Set.mem_univ a) p.property.1⟩
    simp [size]

def localCount : Option ℕ := if a=d then some (if Fintype.card V=1 then 1 else 0)
  else if Fintype.card V≤6 then some (paths G a d).card
  else if complete G a d then some (Fintype.card V-2).factorial else none

theorem sound (C:ℕ) (yes:localCount G a d=some C):C=Nat.card (Endpoints (fun x y=>G x y=true) a d) := by
  unfold localCount at yes
  split at yes
  · subst d;exact (Option.some.inj yes).symm.trans (same G a).symm
  · split at yes
    · exact (Option.some.inj yes).symm.trans (path_count G a d)
    · split at yes
      · exact (Option.some.inj yes).symm.trans (factorial G a d ‹_› (by omega) ‹_›).symm
      · contradiction

#print axioms factorial
#print axioms same
#print axioms sound
end Paper7.PermissionBridgeLocal
