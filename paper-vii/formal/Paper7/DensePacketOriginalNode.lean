import Paper7.DensePacketJetFile

/-! Specialize the ordinary joint packet program to the immutable
creation-time tables, the original Cauchy kernel, the original
residue-distinct probe sequence and the active node's true precision. -/
noncomputable section
namespace Paper7.DensePacketRing.OriginalNode
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf.RingFiles
open NativeDfsLagrange NativeDfsLagrange.Original PermissionModulusSchedule
open FinitePrecision TruncatedProbeMenu NativePackets ProductContraction RootProbes CreatedFactors
open NativePhysicalSlots.File Polynomial
open scoped BigOperators Polynomial

def base (s w : ℕ) : Base→+*Element s w 1 :=
  (AdjoinRoot.of _).comp ((NativeWords.reduce (AdjoinRoot (PermissionModulusLift.lifted s)) w).comp (AdjoinRoot.of _))

variable {a B p₀ b : ℕ} {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
  (G : Layout a B) (left : Row G→V) (right : Col G→U)
  (T : Tables left Bool (FinitePrecision.Word p₀)) (W : Tables right Bool (FinitePrecision.Word p₀))

def pairs (s w b : ℕ) (t : FinitePrecision.Word (a+1)) (j : ℕ) :=
  let R := Element s w 1
  let z := NativeDfsProbe.node (PermissionModulusLift.lifted s) (degree s) w 1 j
  sample G (rowData G left T R b) (colData G right W R b) (weights G t z)
    (sideScalar (R:=R) left T b * sideScalar (R:=R) right W b)

def original (s w b retained : ℕ) (t : FinitePrecision.Word (a+1)) (hw : 0<w)
    (room : wires G*(2^(a+1)-1)+1 ≤ 2^degree s) : Node where
  s := s
  w := w
  ell := 1
  packs := B
  cap := 2^a
  last := wires G*(2^(a+1)-1)
  retained := retained
  contents := fun j => (pairs G left right T W s w b t j.val).units
  limit := fun j => (pairs G left right T W s w b t j.val).limit
  prec := hw
  thick := by decide
  room := room

theorem original_value (s w b d : ℕ) (t : FinitePrecision.Word (a+1)) (hw : 0<w)
    (room : wires G*(2^(a+1)-1)+1 ≤ 2^degree s)
    (j : Fin (wires G*(2^(a+1)-1)+1)) :
    (original G left right T W s w b d t hw room).value j = getProbe G left right T W (Element s w 1) b t
      (NativeDfsProbe.node (PermissionModulusLift.lifted s) (degree s) w 1 j.val) := by
  apply sample_value

theorem interpolation (s w b d : ℕ) (t : FinitePrecision.Word (a+1)) (hw : 0<w)
    (room : wires G*(2^(a+1)-1)+1 ≤ 2^degree s)
    (ht : ∀v,Valid b (T v)) (hv : ∀v,Valid b (W v)) (hl : ∀v,0<Fintype.card (Ports left v))
    (hr : ∀v,0<Fintype.card (Ports right v)) :
    (original G left right T W s w b d t hw room).polynomial =
      localPolynomial G left right T W (Element s w 1) t := by
  let u := original G left right T W s w b d t hw room
  let P := localPolynomial G left right T W (Element s w 1) t
  have sample_ : u.value=fun j => P.eval (u.points j) := by
    funext j
    exact (original_value G left right T W s w b d t hw room j).trans
      (getProbe_correct G left right T W (base s w) t ht hv hl hr (u.points j))
  let f := PermissionModulusLift.lifted s
  letI : Fact (Irreducible (f.map PermissionCoordinateUnramified.red)) := ⟨PermissionModulusLift.irreducible s⟩
  have hs := NativeDfsProbe.separated f (PermissionModulusLift.monic s) (real_degree s)
    w 1 (u.last+1) hw (by decide : 0<1) ((dim s) ▸ room)
  have sep : NativeProbes.Separated u.points := by
    change NativeProbes.Separated (fun j : Fin (u.last+1) => NativeDfsProbe.node f (degree s) w 1 j.val)
    rw [dim s];exact hs
  have degree_ : P.natDegree < u.last+1 := by
    change (localPolynomial G left right T W (Element s w 1) t).natDegree < wires G*(2^(a+1)-1)+1
    rw [local_factor G left right T W (base s w) t ht hv hl hr]
    exact Nat.lt_succ_of_le ((natDegree_C_mul_le ..).trans (packet_degree G t _ _))
  change NativeProbes.interpolate u.points u.value=P
  rw [sample_]
  exact NativeProbes.interpolate_exact _ sep P degree_

theorem jet_file (s w b d : ℕ) (t : FinitePrecision.Word (a+1)) (hw : 0<w)
    (room : wires G*(2^(a+1)-1)+1 ≤ 2^degree s)
    (ht : ∀v,Valid b (T v)) (hv : ∀v,Valid b (W v)) (hl : ∀v,0<Fintype.card (Ports left v))
    (hr : ∀v,0<Fintype.card (Ports right v)) :
    (original G left right T W s w b d t hw room).jets =
      samples s w 1 d (fun j => (localPolynomial G left right T W (Element s w 1) t).coeff j) := by
  unfold Node.jets
  rw [interpolation G left right T W s w b d t hw room ht hv hl hr]
  rfl

end Paper7.DensePacketRing.OriginalNode
#print axioms Paper7.DensePacketRing.OriginalNode.original_value
#print axioms Paper7.DensePacketRing.OriginalNode.jet_file
