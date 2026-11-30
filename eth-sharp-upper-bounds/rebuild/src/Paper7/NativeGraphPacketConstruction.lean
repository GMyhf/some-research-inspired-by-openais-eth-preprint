import Paper7.NativeGraphPacketGroups

/-! The graph itself determines the labels, maximum occupied class and
every packet and port. All edges retain their ordered original vertex
symbols in each coordinate. -/
noncomputable section
namespace Paper7.NativePhysicalSlots.Packing
open MainLayout MainConditional PermissionUniversalBundleLabels SourceSeats
variable {a E V C:ℕ}
def pool (a:ℕ):List (Label a):=List.ofFn (finFunctionFinEquiv.symm:Fin (W a)→Label a)
def keys (V C:ℕ):List (Keys (Fin V) (Fin C)):=List.ofFn (finSumFinEquiv.symm:Fin (V+C)→Fin V⊕Fin C)
def assignment (a:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin C):=generated x y (pool a) (keys V C)
def tags (a:ℕ) (x:Fin E→Fin V) (y:Fin E→Fin C) (i:Fin E):Class a:=
  ((assignment a x y).1 (x i),(assignment a x y).2 (y i))

theorem class_collision (x:Fin E→Fin V) (y:Fin E→Fin C) (delta:ℕ)
    (hl:∀j,Fintype.card {i:Fin E//x i=j}≤delta) (hr:∀j,Fintype.card {i:Fin E//y i=j}≤delta) (c:Class a):
    ((load (tags a x y) c:ℚ)-E/classes a)^2≤2*E*delta:=by
  have full (q:Label a):q∈pool a:=List.mem_ofFn.mpr ⟨finFunctionFinEquiv q,Equiv.symm_apply_apply ..⟩
  have all_ (j:Keys (Fin V) (Fin C)):j∈keys V C:=List.mem_ofFn.mpr ⟨finSumFinEquiv j,Equiv.symm_apply_apply ..⟩
  have h:=collision x y delta hl hr (pool a) full (keys V C) all_ c.1 c.2
  have id:Fintype.card (MainLayout.Label (Fin a) (Fin 64))=classes a:=by
    simp only [MainLayout.Label,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,classes,W,mul_pow]
  rw [id,Fintype.card_fin] at h
  rw [show load (tags a x y) c=SourceFilling.load ((assignment a x y).1∘x) ((assignment a x y).2∘y) c.1 c.2 from original_load ..]
  exact h

theorem constructed (x:Fin E→Fin V) (y:Fin E→Fin C) (delta:ℕ)
    (hl:∀j,Fintype.card {i:Fin E//x i=j}≤delta) (hr:∀j,Fintype.card {i:Fin E//y i=j}≤delta)
    (density:2*(classes a)^2*delta≤E) (axis:2^a*classes a≤E):
    let tag:=tags a x y
    Function.Injective (placement tag) ∧ packets tag*2^a≤3*E ∧
    (∀b d g,64*Fintype.card (lane tag b d g)≤3*E) ∧
    (∀e d,rowTag (symbols (labels tag) d) d.val (placement tag e).1 (placement tag e).2=(assignment a x y).1 (x e) d ∧
      colTag (symbols (labels tag) d) d.val (placement tag e).1 (placement tag e).2=(assignment a x y).2 (y e) d):=by
  let tag:=tags a x y
  have cap:=volume tag delta (class_collision x y delta hl hr) density axis
  exact ⟨unique tag,cap,fun b d g=>(group_size tag b d g).trans cap,port_labels tag⟩

end Paper7.NativePhysicalSlots.Packing
#print axioms Paper7.NativePhysicalSlots.Packing.constructed
