import SharpFixedConcreteNativeJob
import Paper7.NativeDfsRootBaseRing

/- CP74 exact-ring scalar layer for fixed CNF callbacks. -/
namespace SharpETH.Fixed.ConcreteNative
noncomputable section
open Paper7 NativeDfsActive NativeDfsActive.History NativeDfsLeaf
open MainReconstruction FinitePrecision NativeDfsLagrange.Original
open PermissionCoordinateInput PermissionJetRingRegisters
open NativeIncidence Concrete Incidence
open scoped BigOperators Polynomial

theorem positive_maximum (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (desc : List Bool) : 0 < maximum (graph q desc) := by
  let i : Fin (edges q) := ⟨0,q.nonempty⟩
  have a : Nonempty {j : Fin (edges q) // leftEnd q j = leftEnd q i} := ⟨⟨i,rfl⟩⟩
  exact (Fintype.card_pos_iff.mpr a).trans_le
    ((lower (leftEnd q) (leftEnd q i)).trans (Nat.le_max_left _ _))

theorem input_one (p : ℕ) (xs : ℕ→Word p) :
    RootWord.input p 1 xs = algebraMap (Word p) (Jet (Word p) 1) (xs 0) := by
  unfold RootWord.input
  simp only [JetEntrances.representative,Fin.sum_univ_one,Fin.val_zero,
    Polynomial.monomial_zero_left, takeJet]
  rfl

def wordScalar {p : ℕ} (b : Bool) : Word p := if b then 1 else 0

theorem actual_entry_scalar (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (desc : List Bool) (kind : Fin L→RowKind)
    (i : Fin ((L+n)+(R+n))) (bits : List Bool) :
    let h:=(countingJob q desc kind).job
    h.originalEntry i bits =
      algebraMap (Word (n+1)) (Jet (Word (n+1)) 1) (wordScalar (localPred (R:=R) (n:=n) kind i bits)) := by
  intro h
  unfold Direct.Problem.originalEntry
  change RootWord.input (n+1) 1 (localEntry kind i bits)=_
  rw [input_one]
  simp [localEntry,wordScalar]

def scalarNetwork (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (kind : Fin L→RowKind) : NativeNetwork.Net (Word (n+1)) :=
  fromPorts (leftEnd q) (rightEnd q)
    (fun v bits=>wordScalar (localPred (R:=R) (n:=n) kind (Fin.castAdd (R+n) v) bits))
    (fun v bits=>wordScalar (localPred (R:=R) (n:=n) kind (Fin.natAdd (L+n) v) bits))

theorem original_is_scalar (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (desc : List Bool) (kind : Fin L→RowKind) :
    let h:=(countingJob q desc kind).job
    h.original = algebraMap (Word (n+1)) (Jet (Word (n+1)) 1)
      (NativeNetwork.contraction (scalarNetwork q kind)) := by
  intro h
  unfold scalarNetwork
  rw [Direct.map_network]
  unfold Direct.Problem.original
  have hL : (fun (v : Fin (L+n)) bits=>h.originalEntry (Fin.castAdd (R+n) v) bits) =
      (fun v bits=>algebraMap (Word (n+1)) (Jet (Word (n+1)) 1)
        (wordScalar (localPred (R:=R) (n:=n) kind (Fin.castAdd (R+n) v) bits))) := by
    funext v bits
    exact actual_entry_scalar q desc kind _ _
  have hR : (fun (v : Fin (R+n)) bits=>h.originalEntry (Fin.natAdd (L+n) v) bits) =
      (fun v bits=>algebraMap (Word (n+1)) (Jet (Word (n+1)) 1)
        (wordScalar (localPred (R:=R) (n:=n) kind (Fin.natAdd (L+n) v) bits))) := by
    funext v bits
    exact actual_entry_scalar q desc kind _ _
  change NativeNetwork.contraction (fromPorts (leftEnd q) (rightEnd q)
    (fun v bits=>h.originalEntry (Fin.castAdd (R+n) v) bits)
    (fun v bits=>h.originalEntry (Fin.natAdd (L+n) v) bits)) = _
  rw [hL,hR]

theorem constant_read (p : ℕ) (x : Word p) :
    readJet 1 (0:Fin 1) (algebraMap (Word p) (Jet (Word p) 1) x)=x := by
  have h : algebraMap (Word p) (Jet (Word p) 1) x = takeJet 1 (Polynomial.C x) := rfl
  rw [h,read_take]
  simp

theorem coefficient_zero (q : NativeIncidence.Input (L:=L) (R:=R) (n:=n))
    (desc : List Bool) (kind : Fin L→RowKind) :
    let h:=(countingJob q desc kind).job
    h.arr 0 0 = NativeNetwork.contraction (scalarNetwork q kind) := by
  intro h
  rw [Direct.Problem.arr,←h.original_claim]
  change (array _ _ _ (RootWord.embedding _ _ 1 h.original)) 0 0=_
  have hc := RootWord.read_base (PermissionModulusLift.lifted h.g.s)
    (PermissionModulusLift.monic h.g.s) (real_degree h.g.s) (n+1) 1 h.original (0:Fin 1)
  refine hc.trans ?_
  have ha : h.original = algebraMap (Word (n+1)) (Jet (Word (n+1)) 1)
      (NativeNetwork.contraction (scalarNetwork q kind)) := original_is_scalar q desc kind
  rw [ha,constant_read]

#print axioms positive_maximum
#print axioms input_one
#print axioms original_is_scalar
#print axioms coefficient_zero
end
end SharpETH.Fixed.ConcreteNative


