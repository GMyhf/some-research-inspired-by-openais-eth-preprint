import Paper7.OrdinaryMenuBoundaryIntegral
import Paper7.OrdinaryMenuCertifiedRename
import Paper7.AlgebraCompleteRoot

/-! The actual public native representative of a positive-boundary child
reduces to the proved finite-word contraction. All retained addresses,
the true posted point and the physical transport remain unchanged. -/
noncomputable section
namespace Paper7.SourceSeats.Boundary
open NativeNetwork NativePackets NativeTiles NativePacketSum ModeLabels NativeMesh NativeShadow SelectedPacket
open scoped Classical BigOperators
variable {a b u:ℕ} {A S L B:Type} [CommRing A] [CommRing S] [CommRing L] [CommRing B] [Algebra ℚ L]
  (N:Net A) (E:Seat a 64 b≃N.E) (row:N.V→Word a 64) (col:N.W→Word a 64)
  (lab:∀z:Seat a 64 b,(row (N.left (E z)),col (N.right (E z)))=cell z)
  (φ:A→+*B)
theorem row_reduced (i:Fin a) (g:Fin 64) (x:RowBits (tiles (r:=64) (b:=b) i) g):
    φ (retainedRow (pack N E) (owners N E row col lab i) g x)=
      retainedRow (pack (mapNet N φ) E) (owners (mapNet N φ) E row col lab i) g x:=by
  simp only [retainedRow,map_prod]
  rfl
theorem col_reduced (i:Fin a) (g:Fin 64) (x:ColBits (tiles (r:=64) (b:=b) i) g):
    φ (retainedCol (pack N E) (owners N E row col lab i) g x)=
      retainedCol (pack (mapNet N φ) E) (owners (mapNet N φ) E row col lab i) g x:=by
  simp only [retainedCol,map_prod]
  rfl

variable (ha:0<a) (hu:0<u) (ua:u≤a) (um:u≤wires (pack N E).P)
  (nodes:Points a u→Fin (wires (pack N E).P*(2^(a+1)-1)+1)→S) (sep:∀t,NativeProbes.Separated (nodes t))
  (D:NativeShadow.Order S A L)
local notation "G₀" => root N E row col lab ha hu ua um nodes sep
theorem actual_posted (p:ℕ) (t:(G₀).Point) (j:(G₀).Probe) (β:(G₀).Choice p t) (g:Fin 64):
    let i:Fin a:=⟨_,t.property.2.trans_le ua⟩
    let ρ:=NativeWords.reduce A ((G₀).index p t+1)
    ρ (contraction ((G₀).child D p t j β g))=contraction (SelectedRecurrence.childNet (symbols i) i.isLt t.val
      (ρ (D.coeff (nodes t j))) (pack (mapNet N ρ) E) (owners (mapNet N ρ) E row col lab i)
      (fromPick (symbols i) β.val) g):=by
  dsimp only
  apply (Frozen.child_reduce D G₀ p t j β g).trans
  rw [SelectedRecurrence.child_value]
  unfold SelectedPacket.value
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg₂ (·*·) _ rfl
  unfold inherited
  exact congrArg₂ (·*·) (row_reduced N E row col lab (NativeWords.reduce A _) _ g _)
    (col_reduced N E row col lab (NativeWords.reduce A _) _ g _)

variable (marks:∀q:Cell a 64,∀j:Fin b,∀s:Bool,Positive N (E ((q,(j,0)),extreme a s)))
variable {C:Net A} (e:NativeRename.Iso N C)
include marks in
theorem read_posted (p:ℕ) (t:(G₀).Point) (j:(G₀).Probe) (β:(G₀).Choice p t) (g:Fin 64):
    (2:NativeWords.Word A ((G₀).index p t+1))^(64^(a-1)*64^a*b)∣
      NativeWords.reduce A ((G₀).index p t+1) (contraction ((NativeRename.certified e G₀).child D p t j β g)):=by
  rw [NativeRename.certified_child,actual_posted]
  let ρ:=NativeWords.reduce A ((G₀).index p t+1)
  let i:Fin a:=⟨_,t.property.2.trans_le ua⟩
  exact each_child (mapNet N ρ) E row col lab (fun q k v=>positive_map N ρ (marks q k v))
    (ρ.comp (D.coeff.comp D.base)) i t.val (NativeShadow.active t) (ρ (D.coeff (nodes t j))) _ g
end Paper7.SourceSeats.Boundary
#print axioms Paper7.SourceSeats.Boundary.actual_posted
#print axioms Paper7.SourceSeats.Boundary.read_posted
