import Paper7.OrdinaryMenuOrdinalCoefficients
import Paper7.OrdinaryMenuOrdinalFrozen
import Paper7.AlgebraNativePublicLocal

/-! The true canonical native return at the declared child precision
of the numbered marked root. Each original table may contain symbolic
inputs. Their specialization precedes reduction to the actual word. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.NumberedRoot
open SourceSeats SourceFilling SourceHost NativeNetwork NativePackets NativeMesh NativeShadow
open NativeTiles NativePacketSum ModeLabels SelectedPacket
open scoped Classical BigOperators
variable {a h u : ℕ} {E V A B C S R : Type} [Fintype E] [Fintype V]
  [CommRing A] [CommRing B] [CommRing C] [CommRing S] [CommRing R] [Algebra ℚ R]
  (own : E×Bool→V) (l : V→SourceSeats.Word a 64) (c : E→SourceSeats.Word a 64)
  (T : OrdinaryMenu.Tensors own A) (names : OrdinaryMenuPublic.Order E) (ha : 0<a)
  (fit : ∀x y,adjust (oldLoad own l c x y)≤SourceSeats.height a (OrdinaryMenu.baselineQuarter a h))
  (κ : A→+*B) (π : B→+*C)
local notation "P₀" => packed own l c T names ha fit
local notation "Q₀" => owners own l c T names ha fit
local notation "T₁" => (fun v x=>(π.comp κ) (T v x))
local notation "P₁" => packed own l c T₁ names ha fit
local notation "Q₁" => owners own l c T₁ names ha fit

private theorem retained_row (i : Fin a) (g : Fin 64) (x : RowBits (Q₀ i).tiles g) :
    π (retainedRow ((P₀).revalue κ) ((Q₀ i).revalue κ) g x)=retainedRow P₁ (Q₁ i) g x := by
  simp only [retainedRow,map_prod]
  apply Finset.prod_congr rfl
  intro v _
  exact (Observations.lift_row (h:=h) own l c T (π.comp κ) v.val _).symm

private theorem retained_col (i : Fin a) (g : Fin 64) (x : ColBits (Q₀ i).tiles g) :
    π (retainedCol ((P₀).revalue κ) ((Q₀ i).revalue κ) g x)=retainedCol P₁ (Q₁ i) g x := by
  simp only [retainedCol,map_prod]
  apply Finset.prod_congr rfl
  intro v _
  exact (Observations.lift_col (h:=h) own l c T (π.comp κ) v.val _).symm

variable (hu : 0<u) (ua : u≤a) (room : u≤Observations.mass a h)
  (nodes : Points a u→Fin (Observations.mass a h*(2^(a+1)-1)+1)→S)
  (sep : ∀t,NativeProbes.Separated (nodes t)) (D : NativeShadow.Order S B R)
  [Algebra TruncatedProbeMenu.Base B] {I : Type} [Fintype I]
  (basis : Module.Basis I TruncatedProbeMenu.Base B)
local notation "G" => frozen own l c T names ha fit hu ua room nodes sep

theorem canonical_word (p : ℕ) (t : (G).Point) (j : (G).Probe)
    (β : (G).Choice p t) (g : Fin 64) :
    let i : Fin a:=⟨_,t.property.2.trans_le ua⟩
    let ρ:=NativeWords.reduce B ((G).index p t+1)
    ρ (NativePublicTerminal.lift D ((G).revalue κ) basis p t j β g) =
      Observations.child own l c names ha fit (fun v x=>(ρ.comp κ) (T v x))
        i t.val (ρ (D.coeff (nodes t j))) (fromPick (symbols i) β.val) g := by
  dsimp only
  refine (NativePublicTerminal.lift_word D ((G).revalue κ) basis p t j β g).trans ?_
  refine (NativeShadow.Frozen.child_reduce D ((G).revalue κ) p t j β g).trans ?_
  rw [Observations.child,SelectedRecurrence.child_value]
  unfold SelectedPacket.value
  apply Finset.sum_congr rfl
  intro x _
  apply congrArg₂ (·*·) _ rfl
  unfold inherited
  exact congrArg₂ (·*·)
    (retained_row own l c T names ha fit κ (NativeWords.reduce B _) _ g _)
    (retained_col own l c T names ha fit κ (NativeWords.reduce B _) _ g _)

theorem canonical_divides (p : ℕ) (t : (G).Point) (j : (G).Probe)
    (β : (G).Choice p t) (g : Fin 64) :
    let ρ:=NativeWords.reduce B ((G).index p t+1)
    (2:NativeWords.Word B ((G).index p t+1))^(Observations.mass a h/(16*64)) ∣
      ρ (NativePublicTerminal.lift D ((G).revalue κ) basis p t j β g) := by
  dsimp only
  rw [canonical_word own l c T names ha fit κ hu ua room nodes sep D basis p t j β g]
  exact group own l c _ names ha fit _ _ _ ((NativeWords.reduce B _).comp (D.coeff.comp D.base))
    (NativeShadow.active t) _ g

end Paper7.OrdinaryMenuPublic.NumberedRoot
#print axioms Paper7.OrdinaryMenuPublic.NumberedRoot.canonical_word
#print axioms Paper7.OrdinaryMenuPublic.NumberedRoot.canonical_divides
