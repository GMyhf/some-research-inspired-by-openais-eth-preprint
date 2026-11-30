import Paper7.OrdinaryMenuLocalMarkerSeats

/-! Restrict the disagreement count to the marked packets whose two endpoint symbols are the chosen group. These local terms alone give the conservative exponent in the original signed-unit construction. -/
noncomputable section
namespace Paper7.MarkedSeats.LocalTemplates
open FinitePrecision NativePackets NativeTiles NativeCauchy NativeNetwork ModeLabels SelectedRows
open SelectedPacket SelectedRecurrence MarkerBatch MarkerGeometry MarkerHost MenuRows SourceSeats Finset
open scoped Classical BigOperators

variable {a r b b₀ h:ℕ} (q:Copies b ≃ Copies b₀ ⊕ (Fin h×Batch a)) (i:Fin a) (g:Fin r)

private theorem sum_bound {P Q:Type} [Fintype P] [Fintype Q] (e:P↪Q) (f:Q→ℕ):
    (∑p:P,f (e p))≤∑v:Q,f v:=by
  classical
  rw [←sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)

def localRows:Sites h i g×Batch a ↪ ((p:Fin (pages a r b))×Fin ((tiles i).rows p g)) where
  toFun u:=realRow (placement q i) (printed i) (row q i g u.1,u.2)
  inj' :=by
    intro u v same
    have eq_:=(realRow_injective (placement q i) (printed i)) same
    have components:=Prod.mk.inj eq_
    exact Prod.ext (row_injective q i g components.1) components.2

variable {R:Type} [CommRing R]
theorem disagreements (t:FinitePrecision.Word (a+1)) (active:Active i.val t)
    {rest:(g:Fin r)→Bits (tiles (r:=r) (b:=b) i) g→R} {X:Bits (tiles i) g}
    (nz:marked (placement q i) (printed i) rest g X≠0):
    Fintype.card (Sites h i g)*Fintype.card (Batch a)≤8*total (tiles i) t g X:=by
  have localCount:=sum_le_sum (s:=(@univ (Sites h i g) _))
    (fun u _=>slot_lower (placement q i) (printed i) i.isLt t active nz (row q i g u))
  simp only [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at localCount
  apply localCount.trans (Nat.mul_le_mul_left 8 _)
  let cost (u:(p:Fin (pages a r b))×Fin ((tiles i).rows p g)):=
    mistake (tiles i) t u.1 g (packetBits (tiles i) g X u.1) u.2
  have below:=sum_bound (localRows q i g) cost
  rw [Fintype.sum_prod_type,Fintype.sum_sigma] at below
  exact below

private theorem supported {B d K:ℕ} {N:Net R} {s:Symbols B r}
    (F:Packing (host N K a) a B) (O:Ownership F d r) (M:Placement O.tiles s K) (lab:Printed O.tiles s)
    (real:Realizes F O M lab) {X:Bits O.tiles g}
    (nz:inherited O.tiles (retainedRow F O) (retainedCol F O) g X≠0):
    marked M lab (inherited O.tiles (retainedRow F O) (retainedCol F O)) g X≠0:=by
  have pins:clauseRows (R:=R) M lab X=1:=by
    apply prod_eq_one
    intro w _
    apply prod_eq_one
    intro v _
    exact if_neg (fun ⟨c,ne⟩=>ne (old_pins F O M lab real X nz w v.1 v.2 c))
  have columns:equalityCols (R:=R) M lab X=1:=by
    apply prod_eq_one
    intro w _
    apply prod_eq_one
    intro v _
    exact if_neg (fun ⟨_,ne⟩=>ne ((bval_equal ..).mp (old_equalities F O M lab real X nz w v.1 v.2)))
  simpa only [MarkerGeometry.marked,pins,columns,mul_one] using nz

variable (N:Net R) (base:Seat a r b₀ ≃ N.E)
  (l:N.V→SourceSeats.Word a r) (c:N.W→SourceSeats.Word a r)
  (labels:∀u:Seat a r b₀,(l (N.left (base u)),c (N.right (base u)))=cell u)

theorem physical_child (half:b=2*b₀) (balanced:b₀*4=h*Fintype.card (Batch a))
    (t:FinitePrecision.Word (a+1)) (z:R) (φ:TruncatedProbeMenu.Base→+*R)
    (active:Active i.val t) {n:ℕ} (β:Address (symbols (r:=r) (b:=b) i) i.val n):
    (2:R)^(wires (full a (pages a r b))/(16*(r*r)))∣
      contraction (childNet (symbols i) i.isLt t z (packed q N base) (ownership q N base l c labels i) β g):=by
  rw [child_value,←pure_exponent i g half balanced]
  apply group_power (tiles i) (symbols i) i.isLt t z φ (printed i) active
  intro X nz
  have live:=supported g (packed q N base) (ownership q N base l c labels i) (placement q i) (printed i)
    (graph_real q N base l c labels i) nz
  have bound:=disagreements q i g t active live
  omega

#print axioms localRows
#print axioms disagreements
#print axioms physical_child
end Paper7.MarkedSeats.LocalTemplates
