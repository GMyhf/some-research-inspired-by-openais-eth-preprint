import Paper7.FinitePrecisionMarkedSeats
import Paper7.AlgebraSeatedClauses

/-! The exact number of marked rows per retained group, for the
literal uniform full array. Half the physical rows are marked and
their owners partition equally among all r symbols. -/

namespace Paper7.MarkedSeats

open FinitePrecision NativePackets NativeNetwork ModeLabels MarkerBatch MarkerGeometry MarkerHost SourceSeats Finset
open scoped BigOperators

variable {a r b b₀ h:ℕ} (q:Copies b ≃ Copies b₀ ⊕ (Fin h × Batch a))

def wordPerm (e:Fin r ≃ Fin r) : SourceSeats.Word a r ≃ SourceSeats.Word a r := Equiv.piCongrRight fun _=>e

noncomputable def keyPerm (e:Fin r ≃ Fin r) : Fin (blocks a r h) ≃ Fin (blocks a r h) :=
  (key a r h).trans ((Equiv.prodCongr (Equiv.prodCongr (wordPerm e) (wordPerm e)) (Equiv.refl _)).trans (key a r h).symm)

theorem relabel (i:Fin a) (e:Fin r ≃ Fin r) (k:Fin (blocks a r h)) (x:Slot a) :
    MarkerGeometry.rowGroup (placement q i) (keyPerm e k) x=e (MarkerGeometry.rowGroup (placement q i) k x) := by
  cases z:digit i.val x.val <;> simp [MarkerGeometry.rowGroup,placement,keyPerm,wordPerm,z,Equiv.piCongrRight]

theorem group_card (i:Fin a) (g h':Fin r) :
    Fintype.card (RowSlots (placement q i) g)=Fintype.card (RowSlots (placement q i) h') := by
  classical
  let e:=Equiv.swap g h'
  let f:=Equiv.prodCongr (keyPerm (a:=a) (h:=h) e) (Equiv.refl (Slot a))
  apply Fintype.card_congr (Equiv.subtypeEquiv f _)
  intro u
  change MarkerGeometry.rowGroup (placement q i) u.1 u.2=g ↔
    MarkerGeometry.rowGroup (placement q i) (keyPerm e u.1) u.2=h'
  rw [relabel,←show e g=h' from Equiv.swap_apply_left ..,Equiv.apply_eq_iff_eq]

theorem all_groups (i:Fin a) (g:Fin r) :
    r*Fintype.card (RowSlots (placement q i) g)=blocks a r h*2^a := by
  let f (x:Fin (blocks a r h)×Slot a):=MarkerGeometry.rowGroup (placement q i) x.1 x.2
  have hh:=Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  simp only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] at hh
  change (∑u:Fin r,Fintype.card (RowSlots (placement q i) u))=_ at hh
  simpa only [funext (fun u=>group_card q i u g),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,blocks,Fintype.card_prod,Nat.cast_id] using hh

theorem exact_marked (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a)) (i:Fin a) (g:Fin r) :
    2*r*(Fintype.card (RowSlots (placement q i) g)*Fintype.card (Batch a))=wires (full a (pages a r b)) := by
  have grp:=all_groups q i g
  have W:wires (full a (pages a r b))=Fintype.card (Cell a r)*(b*4)*2^a := by
    simp [wires,full,pages]
  rw [W]
  calc
    _=2*(r*Fintype.card (RowSlots (placement q i) g))*Fintype.card (Batch a) := by ring
    _=2*((Fintype.card (Cell a r)*h)*2^a)*Fintype.card (Batch a) := by rw [grp];simp [blocks]
    _=Fintype.card (Cell a r)*(2*(h*Fintype.card (Batch a)))*2^a := by ring
    _=_ := by rw [←balanced,half];ring

theorem exact_exponent (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a)) (i:Fin a) (g:Fin r) :
    Fintype.card (RowSlots (placement q i) g)*Fintype.card (Batch a)/8=wires (full a (pages a r b))/(16*r) := by
  have rp:0<r:=g.isLt.bot_lt
  rw [←exact_marked q half balanced i g]
  rw [show 16*r=2*r*8 by ring,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by positivity:0<2*r)]

variable {R:Type} [CommRing R] (N:Net R) (base:Seat a r b₀ ≃ N.E)
  (l:N.V→SourceSeats.Word a r) (c:N.W→SourceSeats.Word a r)
  (baseCell:∀z:Seat a r b₀,(l (N.left (base z)),c (N.right (base z)))=cell z)

set_option maxHeartbeats 1000000 in
/-- A single graph and full legal packing are fixed before varying the
level, the active node, the ring probe, the mode tuple or the group. -/
theorem linear_return (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a))
    (i:Fin a) (t:FinitePrecision.Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R)
    (active:Active i.val t) {n:ℕ} (β:SelectedRows.Address (symbols (r:=r) (b:=b) i) i.val n) (g:Fin r) :
    (2:R)^(wires (full a (pages a r b))/(16*r)) ∣ contraction
      (SelectedRecurrence.childNet (symbols i) i.isLt t z (packed q N base) (ownership q N base l c baseCell i) β g) := by
  rw [←exact_exponent q half balanced i g]
  exact actual_return (packed q N base) (ownership q N base l c baseCell i) (placement q i) (printed i)
    (graph_real q N base l c baseCell i) i.isLt t z φ active β g

#print axioms exact_marked
#print axioms linear_return

end Paper7.MarkedSeats
