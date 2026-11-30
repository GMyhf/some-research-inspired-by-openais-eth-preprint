import Paper7.AlgebraPermissionUniversalSoft
import Paper7.FinitePrecisionRoutingPorts

/-! The nominal zero-mode child on the actual group, including a nonunit
or signed coefficient at the uniquely addressed column. Each two-port
subdivision has a single surviving spin after the real column sum. -/
namespace Paper7.PermissionUniversalRouting
open FinitePrecision NativePackets NativeTiles NativeCauchy ModeLabels SelectedRows SelectedPacket
  NativePacketSum NativeNetwork MenuRows ZeroMode SubdivisionSpin Finset
open scoped Classical BigOperators
variable {a B d r n:ℕ} {G:Layout a B} {R:Type} [CommRing R] (L:TileMap G d r)
  (s:Symbols B r) (small:d<a) (t:Word (a+1)) (z c:R)

def Matched (K:MatrixEntry G R) (t:Word (a+1)) (c:R):Prop:=∀p i j,K p i j=
  if node (origin a) t=(G.colSlot p j).val-(G.rowSlot p i).val then c else 0

theorem local_row (matrix:Matched (weights G t z) t c) (lab:Printed L s) (p:Fin B) (g:Fin r)
    (i:Fin (L.rows p g)) (x:Cols L p g→Bool):
    localVal L s t z p g i x=c*bitR R (shifted L t p g i x):=by
  classical
  have row:localVal L s t z p g i x=∑j:Cols L p g,if Hit L t p g i j then c*bitR R (x j) else 0:=by
    rw [Fintype.sum_sigma,localVal];apply sum_congr rfl;intro b _
    by_cases h:src s p b=g
    · rw [if_pos h,tileValue];apply sum_congr rfl;intro j _;rw [matrix]
      by_cases v:Hit L t p g i ⟨b,j⟩ <;> simp [Hit] at v <;> simp [Hit,v]
    · rw [if_neg h];symm;apply sum_eq_zero;intro j _;exact (h (lab.col p g b j).symm).elim
  rw [row];by_cases h:∃j,Hit L t p g i j
  · obtain ⟨j,hj⟩:=h;rw [shifted_hit L t p g i x j hj,sum_eq_single j,if_pos hj]
    · intro k _ hk;rw [if_neg (fun q=>hk (hit_unique L t p g i q hj))]
    · simp
  · rw [shifted_missing L t p g i x (fun j q=>h ⟨j,q⟩)];simp only [bitR,Bool.false_eq_true,if_false,mul_zero]
    apply sum_eq_zero;intro j _;rw [if_neg (fun q=>h ⟨j,q⟩)]

noncomputable def factors (g:Fin r) (y:RowBits L g) (x:ColBits L g):R:=
  ∏p,∏i,PermissionUniversalSoft.kernel c (y p i) (route L t g x p i)

theorem packet (matrix:Matched (weights G t z) t c) (lab:Printed L s) (g:Fin r) (y:RowBits L g) (x:ColBits L g):
    (∏p,entry L s small t z (empty s d n) p g (packetBits L g (y,x) p))=factors L t c g y x:=by
  apply prod_congr rfl;intro p _;rw [zero_packet];apply prod_congr rfl;intro i _
  change (if y p i then localVal L s t z p g i (fun j=>x p j.1 j.2) else 1-localVal L s t z p g i (fun j=>x p j.1 j.2))=_
  rw [local_row L s t z c matrix lab];cases y p i <;> cases h:shifted L t p g i (fun j=>x p j.1 j.2) <;> simp [PermissionUniversalSoft.kernel,route,h,bitR]

variable {N:Net R} (F:Packing N a B) (O:Ownership F d r) (D:Binary N)

theorem actual (matrix:Matched (weights F.P t z) t c) (lab:Printed O.tiles s) (g:Fin r):
    contraction (SelectedRecurrence.childNet s small t z F O (empty s d n) g)=
    ∑x:Owned F O g→Bool,∑y:RowBits O.tiles g,retainedRow F O g y*factors O.tiles t c g y (assign F O D (fun u=>x u.1)):=by
  classical
  rw [SelectedRecurrence.child_value,value,Fintype.sum_prod_type,sum_comm,←(assignEquiv F O D g).sum_comp]
  change (∑x:Owned F O g×Bool→Bool,∑y:RowBits O.tiles g,(retainedRow F O g y*retainedCol F O g (assign F O D x))*(∏p,entry O.tiles s small t z (empty s d n) p g (packetBits O.tiles g (y,assign F O D x) p)))=_
  simp_rw [packet O.tiles s small t z c matrix lab,column_product F O D]
  convert collapse (W:=Owned F O g) (fun x=>∑y:RowBits O.tiles g,retainedRow F O g y*factors O.tiles t c g y (assign F O D x)) using 1
  apply sum_congr rfl;intro x _;rw [sum_mul];apply sum_congr rfl;intro y _;ring

#print axioms local_row
#print axioms actual
end Paper7.PermissionUniversalRouting
