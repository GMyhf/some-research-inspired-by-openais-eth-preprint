import Paper7.AlgebraPermissionDiagonalCensus
import Paper7.AlgebraPermissionDiagonalProbeRead
import Paper7.AlgebraPermissionUniversalMarkedCNF

/-! Charts and precision facts for the selected §30.14 physical core. -/
namespace Paper7.CP131CarrierOrder
open DefinitionalCNF CNFCloning PermissionDiagonalSource
open PermissionDiagonalOriginal PermissionDiagonalOrder PermissionDiagonalGeometry
open PermissionUniversalAugmentedSize PermissionUniversalMarkedCNF PermissionUniversalPath
open PermissionUniversalSoft FinitePrecision
open scoped Classical BigOperators
attribute [local instance] Classical.propDecidable
noncomputable section
variable {V U : Type} [Fintype V] [Fintype U]

abbrev Charts (F : CNF V) := (v : V) → Fiber F v ≃ Fin (count F v)
abbrev alloc {F : CNF V} (r : Charts F) (p : Position F) : Clone F :=
  ⟨owner F p,(r (owner F p) ⟨p,rfl⟩).succ⟩

abbrev polarity (F : CNF V) (p : Position F) := F[p.1][p.2].2

noncomputable def sourceBy (F : CNF V) (r : Charts F) : CNF (Clone F) :=
  List.ofFn (fun i : Fin F.length => List.ofFn (fun s : Fin F[i].length =>
    (alloc r ⟨i,s⟩,polarity F ⟨i,s⟩)))

theorem scale_kernel (w k : ℕ) (h : k ≤ w) (x y : ℤ) :
    (((2:ℤ)^k*x : ℤ) : Word w) = (((2:ℤ)^k*y : ℤ) : Word w) ↔
     (x : Word (w-k)) = (y : Word (w-k)) := by
  change (((2:ℤ)^k*x : ℤ) : ZMod (2^w)) = (((2:ℤ)^k*y : ℤ) : ZMod (2^w)) ↔
     (x : ZMod (2^(w-k))) = (y : ZMod (2^(w-k)))
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,ZMod.intCast_eq_intCast_iff_dvd_sub,←mul_sub_left_distrib]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  have he : (2:ℤ)^w = (2:ℤ)^k * (2:ℤ)^(w-k) := by
    rw [←pow_add,Nat.add_sub_of_le h]
  rw [he]
  exact mul_dvd_mul_iff_left (by positivity)

theorem pad_kernel (w k b e : ℕ) (h : k ≤ w) (x y : ℤ) :
    ((((PermissionUniversalPathRead.padding b e 0 : ℕ):ℤ)*((2:ℤ)^k*x) : ℤ) : Word w) =
    ((((PermissionUniversalPathRead.padding b e 0 : ℕ):ℤ)*((2:ℤ)^k*y) : ℤ) : Word w) ↔
    (x : Word (w-k)) = (y : Word (w-k)) := by
  let u := PermissionUniversalPathRead.unit w b e 0
  push_cast
  change (u:Word w) * (2^k * (x:Word w)) = (u:Word w) * (2^k * (y:Word w)) ↔ _
  rw [← scale_kernel w k h x y]
  push_cast
  constructor
  · intro eq
    have cancel := congrArg (fun z : Word w => (((u⁻¹: (Word w)ˣ):Word w))*z) eq
    simpa [←mul_assoc] using cancel
  · exact congrArg (fun z : Word w => (u:Word w) * z)

def reducedSoft (F : CNF V) (j w k : ℕ) : Word (w-k) :=
    ((soft (formula F) (mat^(j+1)) : ℤ) : Word (w-k))

/-- Child and full-probe equality each have exactly the same kernel, not
just an implication in one direction. These hypotheses only fix the physical
dimensions, so polynomials or raw source arrangements may differ. -/
theorem packet_exact_kernel (A : CNF V) (B : CNF U) (j w : ℕ)
    (nv : Fintype.card V = Fintype.card U) (nl : A.length = B.length)
    (nt : total A = total B) (kw : k₀ A j ≤ w) :
    (∀ rank, word A j w rank = word B j w rank ↔
      reducedSoft A j w (k₀ A j) = reducedSoft B j w (k₀ A j)) ∧
    (PermissionDiagonalProbe.probe A j w = PermissionDiagonalProbe.probe B j w ↔
      reducedSoft A j w (k₀ A j) = reducedSoft B j w (k₀ A j)) := by
  have hpos : Fintype.card (Position A) = Fintype.card (Position B) := by
    rw [measured,measured,nt]
  have ha : Fintype.card (Position (G A j)) = Fintype.card (Position (G B j)) := by
    rw [PermissionDiagonalPorts.positions,PermissionDiagonalPorts.positions,hpos]
    simp only [bank,nt]
  have hs : s₁ A j = s₁ B j := by simp only [s₁,bank,nv,nl,nt]
  have hm : m₁ A j = m₁ B j := by unfold m₁; rw [←measured,←measured,ha]
  have hmass : mass_ A j = mass_ B j := by simp only [mass_,hm,hs]
  have hb : b₅ A j = b₅ B j := by
    unfold b₅ PermissionDiagonalGeometry.Spare PermissionDiagonalPairing.Rest PermissionDiagonalPairing.Extra
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,hpos,nt]
  have hk : k₀ A j = k₀ B j := by
    change Fintype.card (Position (G A j)) + b₅ A j = Fintype.card (Position (G B j)) + b₅ B j
    rw [ha,hb]
  have h3 : b₃ A j w = b₃ B j w := by
    rw [PermissionDiagonalCensus.three_count,PermissionDiagonalCensus.three_count,ha,hb,hmass]
  have ext : PermissionDiagonalProbe.exterior A j w = PermissionDiagonalProbe.exterior B j w := by
    rw [PermissionDiagonalCensus.all_other,PermissionDiagonalCensus.all_other,hmass]
  constructor
  · intro rank
    rw [PermissionDiagonalOriginal.physical,PermissionDiagonalOriginal.physical,←h3,←hb,←hk]
    simpa only [reducedSoft] using pad_kernel w _ _ _ kw _ _
  · have hz : (2 : Word w)^w=0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_self (2^w))
    have nil : (2 : Word w)^(w+1)=0 := by rw [pow_succ,hz,zero_mul]
    rw [PermissionDiagonalProbe.physical A j w w nil,PermissionDiagonalProbe.physical B j w w nil,
      ←ext,←h3,←hb,←hk]
    simpa only [reducedSoft] using pad_kernel w _ _ _ kw _ _

def rawNumeric (F : CNF V) (j w rank : ℕ) (full : Bool) : Word w :=
  if full then PermissionDiagonalProbe.probe F j w else word F j w rank

theorem actual_width_ge_dyadic (F : CNF V) (j p H dt : ℕ) : k₀ F j ≤ sourceWidth F j p H dt := by
  have b := (PermissionDiagonalOriginal.budget F j).1
  have m := PermissionDiagonalGeometry.precision F j p H dt
  change k₀ F j ≤ p+8*H*dt+8*mass_ F j*(order_ F j+2+1)
  omega

structure PublicDimensions where
  width : ℕ
  kscale : ℕ
  mainCount : ℕ
  spareCount : ℕ
  outsideCount : ℕ

/-- Precisely the arithmetic scalar metadata from public sizes. No occurrence
order, graph, tensor entry, rank, or answer is among the inputs. -/
def publicDimensions (n r h j p H dt : ℕ) : PublicDimensions :=
  let bank := PermissionDiagonalPorts.copies h j
  let kept := h+4*bank
  let spare := h*j+(2*bank-h*j)*2
  let sz := n+r+5*bank
  let ports := 2*kept
  let mass := PermissionUniversalSchedule.mass (PermissionDiagonalSchedule.lam sz ports)
  let order := PermissionDiagonalSchedule.width sz ports-2
  ⟨p+8*H*dt+8*mass*(order+2+1),kept+spare,mass/128-2*kept-spare,spare,63*(mass/128)⟩

theorem dimensions_match (A : CNF V) (j p H dt : ℕ) :
    let w := sourceWidth A j p H dt
    publicDimensions (Fintype.card V) A.length (total A) j p H dt =
      ⟨w,k₀ A j,b₃ A j w,b₅ A j,PermissionDiagonalProbe.exterior A j w⟩ := by
  have hg : Fintype.card (Position (G A j)) = total A+4*bank A j := by
    rw [PermissionDiagonalPorts.positions,measured]
  have hb : b₅ A j = total A*j+(2*bank A j-total A*j)*2 := by
    unfold b₅ PermissionDiagonalGeometry.Spare PermissionDiagonalPairing.Rest PermissionDiagonalPairing.Extra
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_bool,measured]
  have m : m₁ A j = 2*(total A+4*bank A j) := by rw [m₁,←measured,hg]
  dsimp only
  rw [PermissionDiagonalCensus.three_count,PermissionDiagonalCensus.all_other]
  change publicDimensions (Fintype.card V) A.length (total A) j p H dt =
    PublicDimensions.mk (sourceWidth A j p H dt) (Fintype.card (Position (G A j))+b₅ A j)
      (mass_ A j/128-2*Fintype.card (Position (G A j))-b₅ A j) (b₅ A j) (63*(mass_ A j/128))
  unfold publicDimensions
  simp only [sourceWidth,order_,mass_,hg,hb,m,bank]

end
end Paper7.CP131CarrierOrder
