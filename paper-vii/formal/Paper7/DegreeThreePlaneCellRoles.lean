import Paper7.DegreeThreePlaneSwapSource

/-! The forty genuine inside vertices of a drawn swap are exactly its
eight split vertices, sixteen A-side ladder vertices and sixteen B-side
ladder vertices. The physical phase shares only inter-tile rungs. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
abbrev Role:Type:=(Fin 4×Fin 2)⊕((Fin 4×Fin 4)⊕(Fin 4×Fin 4))
def reference:Role→ℕ
  | .inl (r,v)=>16+2*r.val+v.val
  | .inr (.inl (r,u))=>24+8*(r.val+1)+2*u.val
  | .inr (.inr (r,u))=>24+8*r.val+2*u.val+1
def locate (a:ℕ):Fin 40:=((List.finRange 40).find? (fun v:Fin 40=>decide (oldVertex v.val=a))).getD 0
def placeRole (v:Role):Fin 40:=locate (reference v)
private theorem found:∀v,oldVertex (placeRole v)=reference v:=by decide
private theorem roles:Function.Injective reference:=by decide
theorem placement_iff (u v:Role):placeRole u=placeRole v ↔ u=v:=
  ⟨fun h=>roles ((found _).symm.trans ((congrArg (fun i:Fin 40=>oldVertex i.val) h).trans (found _))),congrArg _⟩
private theorem all_:∀j:Fin 40,∃r:Role,placeRole r=j:=by decide
noncomputable def locations:Role≃Fin 40:=Equiv.ofBijective placeRole ⟨fun _ _ h=>(placement_iff _ _).mp h,all_⟩
theorem exact_reference (r:Role):oldVertex (locations r)=reference r:=found r

def diamond (r:Fin 4) (v:Fin 2):Fin 40:=placeRole (.inl (r,v))
def evenHalf (r u:Fin 4):Fin 40:=placeRole (.inr (.inl (r,u)))
def oddHalf (r u:Fin 4):Fin 40:=placeRole (.inr (.inr (r,u)))
theorem diamond_ref (r:Fin 4) (v:Fin 2):oldVertex (diamond r v)=16+2*r.val+v.val:=found _
theorem even_ref (r u:Fin 4):oldVertex (evenHalf r u)=24+8*(r.val+1)+2*u.val:=found _
theorem odd_ref (r u:Fin 4):oldVertex (oddHalf r u)=24+8*r.val+2*u.val+1:=found _
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.SwapTile.locations
