import Paper7.AlgebraPermissionDiagonalProbe
import Paper7.MainReconstruction
import HistogramDigits
import Mathlib.Algebra.Polynomial.BigOperators

/-!
Four-category interpolation for the *same* measured §30.14 geometry.
The low-width coefficient file below is not the literal high-precision call.
These algebraic theorems do not assert a Turing-machine running time.
-/
noncomputable section
namespace Paper7.DiagonalHistogram
open scoped BigOperators Classical Polynomial
open Finset PermissionUniversalSoft

abbrev Box (h : ℕ) := Fin 4 → Fin (h+2)
def radixDigits {h : ℕ} (v : Box h) := List.ofFn fun i => (v i).val
def addr {h : ℕ} (v : Box h) := Nat.ofDigits (h+2) (radixDigits v)

theorem radixDigits_lt {h : ℕ} (v : Box h) : ∀ d ∈ radixDigits v, d < h+2 := by
  intro d hd
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact (v i).isLt

theorem addr_lt {h : ℕ} (v : Box h) : addr v < (h+2)^4 := by
  simpa [addr,radixDigits] using
    Nat.ofDigits_lt_base_pow_length (b:=h+2) (by omega) (radixDigits_lt v)

theorem addr_injective (h : ℕ) : Function.Injective (addr (h:=h)) := by
  intro u v e
  have eqd := Nat.ofDigits_inj_of_len_eq (b:=h+2) (by omega)
    (show (radixDigits u).length=(radixDigits v).length by simp [radixDigits])
    (radixDigits_lt u) (radixDigits_lt v) e
  have eqf := List.ofFn_inj.mp eqd
  funext i
  exact Fin.ext (congrFun eqf i)

theorem addr_sum {h : ℕ} (v : Box h) :
    addr v = ∑ i : Fin 4, (v i).val * (h+2)^i.val := by
  simp [addr,radixDigits,List.ofFn_succ,Fin.sum_univ_succ,Nat.ofDigits,Fin.val_succ]
  ring

def kind (a b : Bool) : Fin 4 :=
  if a then (if b then 3 else 2) else (if b then 1 else 0)

def entries {R : Type*} (Q : Matrix Bool Bool R) (i : Fin 4) :=
  ![Q false false, Q false true, Q true false, Q true true] i

@[simp] theorem entries_kind {R : Type*} (Q : Matrix Bool Bool R) (a b : Bool) :
    entries Q (kind a b)=Q a b := by cases a <;> cases b <;> rfl

variable {U : Type} [Fintype U]
abbrev Spin (U : Type) := U × Bool → Bool

def tag (z : Spin U) (e : U) := kind (z (e,false)) (z (e,true))
def hist (z : Spin U) : Box (Fintype.card U) := fun j =>
  ⟨(univ.filter fun e => tag z e=j).card,
   lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp)⟩

def weight (W : Weights U ℤ) (v : Box (Fintype.card U)) : ℤ :=
  ∑ z ∈ univ.filter (fun z => hist z=v), W z

theorem classes_monomial {R : Type*} [CommMonoid R] (z : Spin U) (a : Fin 4→R) :
    (∏ i, a i ^ (hist z i).val) = ∏ e, a (tag z e) := by
  simpa [hist] using (Finset.prod_fiberwise' univ (tag z) a)

theorem addr_sum_edges (z : Spin U) :
    addr (hist z) = ∑ e, (Fintype.card U + 2)^(tag z e).val := by
  rw [addr_sum]
  simpa [hist] using
    (Finset.sum_fiberwise' univ (tag z) (fun i => (Fintype.card U+2)^i.val))

theorem interpolate_signed (W : Weights U ℤ) (Q : Matrix Bool Bool ℤ) :
    (∑ v : Box (Fintype.card U), weight W v * ∏ i, (entries Q i)^(v i).val) = soft W Q := by
  unfold weight soft
  simp_rw [Finset.sum_mul]
  calc
    _ = ∑ z : Spin U, W z * ∏ i, (entries Q i)^(hist z i).val := by
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Spin U)) hist
        (fun z => W z * ∏ i, entries Q i^(hist z i).val)]
      apply sum_congr rfl; intro v _
      apply sum_congr rfl; intro z hz
      rw [(mem_filter.mp hz).2]
    _ = _ := by
      apply sum_congr rfl; intro z _
      rw [classes_monomial]; simp [tag]

theorem abs_weight_le (W : Weights U ℤ) (hw : ∀ z, |W z|≤1)
    (v : Box (Fintype.card U)) : |weight W v| ≤ (2:ℤ)^(2*Fintype.card U) := by
  let s := univ.filter (fun z : Spin U => hist z=v)
  calc
    |weight W v| ≤ ∑ z ∈ s, |W z| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z ∈ s, (1:ℤ) := sum_le_sum (fun z _ => hw z)
    _ ≤ (Fintype.card (Spin U) : ℤ) := by
      simp only [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast (card_le_univ s)
    _ = _ := by simp [Spin,Nat.mul_comm]

def spectrum {R : Type*} [CommRing R] (W : Weights U ℤ) : R[X] :=
  ∑ z : Spin U, Polynomial.monomial (addr (hist z)) (W z : R)

theorem spectrum_coeff {R : Type*} [CommRing R] (W : Weights U ℤ)
    (v : Box (Fintype.card U)) : (spectrum (R:=R) W).coeff (addr v) = (weight W v : R) := by
  unfold spectrum weight
  rw [Polynomial.finset_sum_coeff]
  push_cast
  simp only [Polynomial.coeff_monomial]
  simp_rw [(addr_injective _).eq_iff]
  rw [Finset.sum_filter]

theorem local_monomials_make_spectrum {R : Type} [CommRing R] (W : Weights U ℤ) :
    soft (fun z => Polynomial.C (W z : R)) (fun a b =>
      (Polynomial.X:R[X]) ^ ((Fintype.card U+2)^(kind a b).val)) = spectrum (R:=R) W := by
  unfold spectrum soft
  apply sum_congr rfl; intro z _
  change Polynomial.C (W z : R) * (∏ e, (Polynomial.X:R[X])^
    ((Fintype.card U+2)^(tag z e).val)) = _
  rw [Finset.prod_pow_eq_pow_sum,←addr_sum_edges,Polynomial.C_mul_X_pow_eq_monomial]

abbrev lowWidth (h : ℕ) := 2*h+2

theorem centered_coeff (W : Weights U ℤ) (hw : ∀z, |W z|≤1) (v : Box (Fintype.card U)) :
    ((spectrum (R:=FinitePrecision.Word (lowWidth (Fintype.card U))) W).coeff
      (addr v)).valMinAbs = weight W v := by
  rw [spectrum_coeff]
  apply PermissionUniversalDecode.center
  have hb : (weight W v).natAbs ≤ 2^(2*Fintype.card U) := by
    exact_mod_cast (show ((weight W v).natAbs : ℤ) ≤ (2:ℤ)^(2*Fintype.card U) by
      rw [Int.natCast_natAbs]; exact abs_weight_le W hw v)
  dsimp only [lowWidth]
  rw [pow_add]
  have pos := Nat.two_pow_pos (2*Fintype.card U)
  omega

/-- Exact original jet coordinates needed by the postprocessor. -/
def histFile (W : Weights U ℤ) :
    Fin ((Fintype.card U+2)^4) → FinitePrecision.Word (lowWidth (Fintype.card U)) :=
  fun i => (spectrum (R:=FinitePrecision.Word (lowWidth (Fintype.card U))) W).coeff i.val

/-- Only bounded-index, finite-ring words are supplied to this decoder. -/
def unpack {h : ℕ} (x : Fin ((h+2)^4) → FinitePrecision.Word (lowWidth h))
    (Q : Matrix Bool Bool ℤ) : ℤ :=
  ∑ v : Box h, (x ⟨addr v,addr_lt v⟩).valMinAbs * ∏ i, (entries Q i)^(v i).val

theorem unpack_file (W : Weights U ℤ) (hw : ∀z, |W z|≤1) (Q : Matrix Bool Bool ℤ) :
    unpack (histFile W) Q = soft W Q := by
  unfold unpack histFile
  simp_rw [centered_coeff W hw]
  exact interpolate_signed W Q

theorem coeff_zero_above {R : Type*} [CommRing R] (W : Weights U ℤ) (k : ℕ)
    (hk : (Fintype.card U+2)^4 ≤ k) : (spectrum (R:=R) W).coeff k=0 := by
  unfold spectrum
  simp only [Polynomial.finset_sum_coeff,Polynomial.coeff_monomial]
  apply sum_eq_zero; intro z _
  exact if_neg (Nat.ne_of_lt (lt_of_lt_of_le (addr_lt (hist z)) hk))

abbrev jetLength (h : ℕ) := (h+2)^4
abbrev WSmall (h : ℕ) := FinitePrecision.Word (lowWidth h)
open MainReconstruction

/-- The contraction used by the single low-precision call, in the D1 base jet ring. -/
def jetAnswer (W : Weights U ℤ) : Jet (WSmall (Fintype.card U)) (jetLength (Fintype.card U)) :=
  soft (fun z => takeJet _ (Polynomial.C (W z : WSmall (Fintype.card U)))) (fun a b =>
    takeJet _ ((Polynomial.X : (WSmall (Fintype.card U))[X])^
      ((Fintype.card U+2)^(kind a b).val)))

theorem jetAnswer_spectrum (W : Weights U ℤ) :
    jetAnswer W = takeJet _ (spectrum (R:=WSmall (Fintype.card U)) W) := by
  rw [←local_monomials_make_spectrum, PermissionUniversalSoft.mapped]
  rfl

theorem jetAnswer_file (W : Weights U ℤ) (i : Fin (jetLength (Fintype.card U))) :
    readJet _ i (jetAnswer W) = histFile W i := by
  rw [jetAnswer_spectrum, read_take]
  rfl

open DefinitionalCNF CNFCloning PermissionDiagonalOriginal PermissionUniversalPath

/-- The four-digit addresses are precisely the whole coefficient file, without holes. -/
def addrEquiv (h : ℕ) : Box h ≃ Fin (jetLength h) :=
  Equiv.ofBijective (fun v => ⟨addr v,addr_lt v⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨(fun _ _ eqv => addr_injective h (congrArg Fin.val eqv)),by simp [Box, jetLength]⟩)

theorem histFile_small (W : Weights U ℤ) (hw : ∀z, |W z|≤1)
    (i : Fin (jetLength (Fintype.card U))) :
    2*(histFile W i).valMinAbs.natAbs < 2^(lowWidth (Fintype.card U)) := by
  obtain ⟨v,rfl⟩ := (addrEquiv _).surjective i
  change 2*((spectrum (R:=WSmall (Fintype.card U)) W).coeff (addr v)).valMinAbs.natAbs < _
  rw [centered_coeff W hw]
  have hb : (weight W v).natAbs ≤ 2^(2*Fintype.card U) := by
    exact_mod_cast (show ((weight W v).natAbs : ℤ) ≤ (2:ℤ)^(2*Fintype.card U) by
      rw [Int.natCast_natAbs]; exact abs_weight_le W hw v)
  dsimp only [lowWidth]
  rw [pow_add]
  have pos := Nat.two_pow_pos (2*Fintype.card U)
  omega

theorem digit_addr {h : ℕ} (v : Box h) (i : Fin 4) :
    (addr v / (h+2)^i.val) % (h+2) = (v i).val := by
  have hz : i.val < (radixDigits v).length := by simp [radixDigits]
  simpa only [addr,radixDigits,List.getElem_ofFn,Fin.eta] using Paper7.DiagonalClockAudit.div_mod_ofDigits (h+2)
    (radixDigits v) i.val hz (by omega) (radixDigits_lt v)

/-- Form directly usable by the flat file iterator. -/
theorem unpack_flat {h : ℕ} (x : Fin ((h+2)^4) → WSmall h) (Q : Matrix Bool Bool ℤ) :
    unpack x Q =
      ∑ r : Fin ((h+2)^4), (x r).valMinAbs *
        ∏ i : Fin 4, (entries Q i)^((r.val/(h+2)^i.val)%(h+2)) := by
  rw [←(addrEquiv h).sum_comp]
  unfold unpack
  apply sum_congr rfl; intro v _
  change _ = (x ⟨addr v,addr_lt v⟩).valMinAbs *
    (∏ i : Fin 4, (entries Q i)^((addr v/(h+2)^i.val)%(h+2)))
  simp_rw [digit_addr]

/-- Form usable by an ordinary accumulator modulo the target word width. -/
theorem unpack_word_flat {h : ℕ} (w : ℕ) (x : Fin ((h+2)^4) → WSmall h)
    (Q : Matrix Bool Bool ℤ) :
    ((unpack x Q : ℤ) : FinitePrecision.Word w) =
      ∑ r : Fin ((h+2)^4), ((x r).valMinAbs : FinitePrecision.Word w) *
        ∏ i : Fin 4, ((entries Q i : ℤ) : FinitePrecision.Word w)^
            ((r.val/(h+2)^i.val)%(h+2)) := by
  rw [unpack_flat]
  push_cast
  rfl

/-- Same high-width integer readout, with the original chart and all of its padding retained. -/
def reconstruct {V : Type} [Fintype V] (F : CNF V) (j w : ℕ) (full : Bool)
    (x : Fin ((Fintype.card (Position F)+2)^4) →
        FinitePrecision.Word (lowWidth (Fintype.card (Position F)))) : FinitePrecision.Word w :=
  let threes := if full then PermissionDiagonalProbe.exterior F j w+b₃ F j w else b₃ F j w
  (((PermissionUniversalPathRead.padding threes (b₅ F j) 0 : ℕ) : ℤ) *
    ((2:ℤ)^(k₀ F j) * unpack x (mat^(j+1))) : ℤ)

/-- Equality of the actual addressed word, not merely of its decoded count. -/
theorem same_child_word {V : Type} [Fintype V] (F : CNF V)
    (used : Function.Surjective (owner F)) (j w rank : ℕ) :
    reconstruct F j w false (histFile (formula F)) = word F j w rank := by
  rw [PermissionDiagonalOriginal.physical]
  simp [reconstruct,unpack_file _ (PermissionUniversalFormula.boolean_rows F used)]

theorem same_full_probe {V : Type} [Fintype V] (F : CNF V)
    (used : Function.Surjective (owner F)) (j w : ℕ) :
    reconstruct F j w true (histFile (formula F)) = PermissionDiagonalProbe.probe F j w := by
  have zero : (2:FinitePrecision.Word w)^w=0 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^w)
  have nil : (2:FinitePrecision.Word w)^(w+1)=0 := by rw [pow_succ,zero,zero_mul]
  rw [PermissionDiagonalProbe.physical F j w w nil]
  simp [reconstruct,unpack_file _ (PermissionUniversalFormula.boolean_rows F used)]

#print axioms histFile_small
#print axioms digit_addr
#print axioms unpack_flat
#print axioms unpack_word_flat
#print axioms jetAnswer_spectrum
#print axioms jetAnswer_file
#print axioms addr_lt
#print axioms addr_injective
#print axioms addr_sum_edges
#print axioms abs_weight_le
#print axioms local_monomials_make_spectrum
#print axioms spectrum_coeff
#print axioms centered_coeff
#print axioms unpack_file
#print axioms coeff_zero_above
#print axioms same_child_word
#print axioms same_full_probe
end Paper7.DiagonalHistogram
