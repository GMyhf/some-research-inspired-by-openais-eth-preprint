import Paper7.NativePhysicalTileSheet

/-! The packet lattice is built from the original ordered physical
edge list. A real edge is retained exactly once, and the two packet
ends have identical physical slot numbers. -/
namespace Paper7.NativePhysicalSlots
open NativePackets ModeLabels
variable {a B E:ℕ}

abbrev Locations (a B E:ℕ):=Fin E→Fin B×Fin (2^a)
def occurs (edges:Locations a B E) (p:Fin B) (i:Fin (2^a)):Bool:=
  (List.finRange E).any (fun e=>decide (edges e=(p,i)))

theorem occurs_iff (edges:Locations a B E) (p:Fin B) (i:Fin (2^a)):
    occurs edges p i=true ↔ ∃e,edges e=(p,i):=by simp [occurs,List.any_eq_true]

def fromEdges (edges:Locations a B E):Sheet a B:=⟨occurs edges⟩

def located (edges:Locations a B E) (e:Fin E):Row (fromEdges edges).layout:=
  ⟨(edges e).1,ordinal _ (edges e).2 ((occurs_iff ..).mpr ⟨e,rfl⟩)⟩

theorem same_seat (edges:Locations a B E) (e:Fin E):
    ((located edges e).1,(fromEdges edges).layout.rowSlot (located edges e).1 (located edges e).2)=edges e:=by
  apply Prod.ext
  · rfl
  · exact occupied_ordinal _ _ ((occurs_iff ..).mpr ⟨e,rfl⟩)

theorem complete (edges:Locations a B E):Function.Surjective (located edges):=by
  rintro ⟨p,j⟩
  let i:=physical (occurs edges p) j
  obtain ⟨e,at_⟩:=(occurs_iff edges p i).mp (occupied _ j)
  refine ⟨e,?_⟩
  let slotOn:((k:Fin B)×Fin (slots (occurs edges k)).length)→Fin B×Fin (2^a):=fun z=>(z.1,physical (occurs edges z.1) z.2)
  have inj:Function.Injective slotOn:=by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    have eq:u=v:=congrArg Prod.fst h;subst v
    exact congrArg (Sigma.mk u) (physical_inj _ (congrArg Prod.snd h))
  exact inj ((same_seat edges e).trans at_)

theorem placement (edges:Locations a B E) (unique:Function.Injective edges):Function.Bijective (located edges):=by
  refine ⟨?_,complete edges⟩
  intro x y h
  apply unique
  rw [←same_seat edges x,←same_seat edges y,h]

theorem wire_count (edges:Locations a B E) (unique:Function.Injective edges):
    NativePackets.wires (fromEdges edges).layout=E:=by
  have size:=Fintype.card_congr (Equiv.ofBijective (located edges) (placement edges unique))
  simpa only [Fintype.card_fin,Fintype.card_sigma,Row,NativePackets.wires] using size.symm

end Paper7.NativePhysicalSlots
#print axioms Paper7.NativePhysicalSlots.wire_count
