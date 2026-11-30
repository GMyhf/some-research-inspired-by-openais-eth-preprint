import Paper7.NativePhysicalLaneScan

/-! In a legal original placement every edge retains both independent
port settings. In particular, identifying the two physical slot
numbers does not identify the row and column Boolean values. -/
namespace Paper7.NativePhysicalSlots.File
variable {a B E:ℕ}

theorem flag_at (e:Locations a B E) (unique:Function.Injective e) (b:Fin E→Bool) (j:Fin E):
    flags e (e j).1 b (e j).2=b j:=by
  apply Bool.eq_iff_iff.mpr
  rw [flags_]
  constructor
  · rintro ⟨k,loc,bit⟩;have same:k=j:=unique loc;exact same ▸ bit
  · intro bit;exact ⟨j,rfl,bit⟩

theorem original_edges (e:Locations a B E) (unique:Function.Injective e) (Y X:Fin E→Bool):
    NativePackets.wires (fromEdges e).layout=E ∧ Function.Bijective (located e) ∧
      ∀j,((located e j).1,(fromEdges e).layout.rowSlot (located e j).1 (located e j).2)=e j ∧
        flags e (e j).1 Y (e j).2=Y j ∧ flags e (e j).1 X (e j).2=X j:=
  ⟨wire_count e unique,placement e unique,fun j=>⟨same_seat e j,flag_at e unique Y j,flag_at e unique X j⟩⟩
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.original_edges
