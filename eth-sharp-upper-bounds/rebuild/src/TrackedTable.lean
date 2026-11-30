import NativeSharpAdapter
import Paper7.NativeDfsArchiveLookup
import Paper7.AlgebraPermissionCompanionPrint

/-!
The shared bank stores one canonical modular V-jet for each attainable
monomial count y, not one coefficient per retained support. Its rows are
exactly the printed quadratic-basis parity lift. Every numeric coefficient
is a fixed p-bit residue; no coefficient/power is written in unary.
-/
noncomputable section
namespace SharpETH.Compact.TrackedTable
open Paper7 Polynomial
open scoped BigOperators Polynomial
open NativeDfsControl NativeDfsControl.Files
open NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def rowCoeff (p d y j : ℕ) : Coeff p :=
  ((Paper7.MainParity.digit (Paper7.MainParity.printed d) j).eval (y : ℤ) *
    (Paper7.MainParity.h.eval (y : ℤ))^j : ℤ)

/-- Ordinary little-endian coefficient word exactly matching D1. -/
def row (p d y : ℕ) : List Bool :=
  PermissionCoordinateInput.words p (d+1) (rowCoeff p d y)

def rows (p d Y : ℕ) : List (List Bool) :=
  (List.range (Y+1)).map (row p d)

theorem coefficient (p d y : ℕ) (j : Fin (d+1)) :
    readJet p (d+1) j (trackJet p d y) = rowCoeff p d y j.val := by
  rw [trackJet,read_take,Polynomial.coeff_map,Paper7.MainParity.track_coeff,if_pos j.isLt]
  rfl

theorem row_exact (p d y : ℕ) :
    row p d y = PermissionCoordinateInput.words p (d+1)
      (finiteReads p (d+1) (trackJet p d y)) := by
  unfold row PermissionCoordinateInput.words
  apply List.flatMap_congr
  intro j hj
  rw [finiteReads, dif_pos (List.mem_range.mp hj), coefficient]

theorem row_bytes (p d y : ℕ) : (row p d y).length = (d+1)*p := by
  exact PermissionCoordinateInput.bytes ..

theorem coeff_bits (p d y j : ℕ) :
    (rowCoeff p d y j).val < 2^p := (rowCoeff p d y j).val_lt

theorem row_index (p d Y : ℕ) (y : Fin (Y+1)) :
    (rows p d Y)[y.val]'(by simp [rows, y.isLt]) = row p d y.val := by
  simp [rows]

theorem bank_bits (p d Y : ℕ) :
    (List.flatten (rows p d Y)).length = (Y+1)*(d+1)*p := by
  unfold rows
  rw [List.length_flatten,List.map_map]
  have eq : List.map (List.length ∘ row p d) (List.range (Y+1)) =
      List.replicate (Y+1) ((d+1)*p) := by
    simp [Function.comp_def,row_bytes]
  simp [eq,List.sum_replicate,Nat.mul_assoc]

/-- A concrete prefix-framed monomial stream, one separator per term.
The exact monomial payload can be any legal binary input serialization. -/
def monoStream (monomials : List (List Bool)) : List Bool :=
  monomials.flatMap (fun word => Files.pair word [])

theorem monoStream_count (monomials : List (List Bool)) :
    monomials.length ≤ (monoStream monomials).length := by
  induction monomials with
  | nil => simp [monoStream]
  | cons a xs ih =>
      simp only [monoStream,List.flatMap_cons,List.length_append,List.length_cons,
        Product.pair_size,List.length_nil] at *
      omega

theorem bank_poly (p d Y B : ℕ) (hp : p ≤ B+1) (hd : d ≤ B) (hy : Y ≤ B) :
    (List.flatten (rows p d Y)).length ≤ (B+1)^3 := by
  rw [bank_bits,pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ hy) (Nat.succ_le_succ hd)) hp

#print axioms coefficient
#print axioms row_exact
#print axioms row_bytes
#print axioms coeff_bits
#print axioms row_index
#print axioms bank_bits
#print axioms monoStream_count
#print axioms bank_poly

/-- Padded binary addresses distinguish every row, even at Y=0. -/
def key (Y x : ℕ) : Fin (Y+1) → Bool := fun i => x.testBit i.val

theorem key_eq_iff (Y x y : ℕ) (hx : x ≤ Y) (hy : y ≤ Y) :
    key Y x = key Y y ↔ x = y := by
  constructor
  · intro e
    have e' := congrArg (fun k : Fin (Y+1) → Bool => lowNum (List.ofFn k)) e
    change lowNum (List.ofFn (fun i : Fin (Y+1) => x.testBit i)) =
      lowNum (List.ofFn (fun i : Fin (Y+1) => y.testBit i)) at e'
    rw [← lowBits_matches_native, ← lowBits_matches_native,
      lowNum_lowBits ((Nat.lt_succ_of_le hx).trans (Nat.lt_two_pow_self)),
      lowNum_lowBits ((Nat.lt_succ_of_le hy).trans (Nat.lt_two_pow_self))] at e'
    exact e'
  · rintro rfl
    rfl

open NativeDfsControl.Archive in
/-- Every row and every bit is present in the same archive; only the
query key changes. The numeric key is a padded binary word. -/
def archiveQuery (p d Y : ℕ) (y : Fin (Y+1)) : Query :=
  let W := (d+1)*p
  ⟨Y+1, (Y+1)*W, key Y y.val, (fun j => key Y (j/W)),
    (fun j => ((row p d (j/W))[j%W]?).getD false)⟩

private theorem onlyRow {α : Type} (n y : ℕ) (hy : y<n) (r : List α) :
    (List.range n).flatMap (fun a => if a=y then r else []) = r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    by_cases eq : n=y
    · have len : (List.range n).flatMap (fun a => if a=y then r else []) = [] := by
        have h := List.flatMap_congr (l := List.range n)
          (f := fun a => if a=y then r else []) (g := fun _ => [])
          (fun a ha => if_neg (by have := List.mem_range.mp ha; omega))
        rw [h]
        exact List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
      rw [len,if_pos eq,List.nil_append]
    · rw [ih (by omega),if_neg eq,List.append_nil]

open NativeDfsControl.Archive in
theorem lookup_answer (p d Y : ℕ) (y : Fin (Y+1)) :
    (archiveQuery p d Y y).answer = row p d y.val := by
  let W := (d+1)*p
  by_cases w : 0<W
  · change (List.range ((Y+1)*W)).flatMap (archiveQuery p d Y y).hit = _
    rw [← PermissionCompanionPrint.rect (Y+1) W,List.flatMap_assoc]
    calc
      _ = (List.range (Y+1)).flatMap (fun a => if a=y.val then row p d y.val else []) := by
        apply List.flatMap_congr
        intro a ha
        let ha' := List.mem_range.mp ha
        simp only [List.flatMap_map]
        have hhit (b : ℕ) (hb : b<W) :
            (archiveQuery p d Y y).hit (a*W+b) =
              if a=y.val then [((row p d a)[b]?).getD false] else [] := by
          have hd : (a*W+b)/W=a := by
            rw [Nat.mul_comm a W,Nat.mul_add_div w,Nat.div_eq_of_lt hb,Nat.add_zero]
          have hm : (a*W+b)%W=b := Nat.mul_add_mod_of_lt hb
          change (if key Y y.val=key Y ((a*W+b)/W) then
            [((row p d ((a*W+b)/W))[(a*W+b)%W]?).getD false] else []) = _
          rw [hd,hm]
          have hy : y.val ≤ Y := by omega
          have ha : a ≤ Y := by omega
          by_cases he : a=y.val
          · simp [he]
          · exact (if_neg (fun eq => he ((key_eq_iff Y y.val a hy ha).mp eq).symm)).trans
              (if_neg he).symm
        calc
          _ = (List.range W).flatMap (fun b => if a=y.val then
                [((row p d a)[b]?).getD false] else []) :=
            List.flatMap_congr (fun b hb => hhit b (List.mem_range.mp hb))
          _ = _ := by
            by_cases h : a=y.val
            · subst a
              simp only [if_true]
              rw [← List.map_eq_flatMap]
              apply List.ext_getElem
              · simp [W,row_bytes]
              · intro i h₁ h₂
                simp [List.getElem?_eq_getElem h₂]
            · rw [if_neg h]
              exact List.flatMap_eq_nil_iff.mpr (fun _ _ => if_neg h)
      _ = _ := onlyRow (Y+1) y.val y.isLt (row p d y.val)
  · have zero : W=0 := by omega
    change (List.range ((Y+1)*W)).flatMap (archiveQuery p d Y y).hit = _
    have empty : row p d y.val = [] := List.length_eq_zero_iff.mp
      ((row_bytes p d y.val).trans zero)
    rw [zero,Nat.mul_zero,List.range_zero,List.flatMap_nil,empty]

theorem lookup_machine (p d Y : ℕ) :
    ∃ D : Decider, ∃ o : Fin D.k, ∃ C e : ℕ, ∀ (y : Fin (Y+1)),
      let src := (archiveQuery p d Y y).file
      ∃ t ≤ C*(src.length+1)^e, FileCall.Returns D o
        (Fields.word src) (Fields.word (row p d y.val)) t t := by
  obtain ⟨D,o,C,e,run⟩ := NativeDfsControl.Archive.lookup.returns
  refine ⟨D,o,C,e,?_⟩
  intro y
  simpa only [lookup_answer] using run (archiveQuery p d Y y)

theorem archive_size (p d Y : ℕ) (y : Fin (Y+1)) :
    (archiveQuery p d Y y).file.length =
      2*(Y+1) + (Y+1)*((d+1)*p)*(Y+1+1)+1 := by
  rw [NativeDfsControl.Archive.Query.file,Product.pair_size,List.length_ofFn,
    NativeDfsControl.Archive.bank_size]
  simp only [archiveQuery]

#print axioms key_eq_iff
#print axioms lookup_answer
#print axioms lookup_machine
#print axioms archive_size

theorem archive_shared (p d Y : ℕ) (x y : Fin (Y+1)) :
    (archiveQuery p d Y x).bank = (archiveQuery p d Y y).bank := rfl

theorem archive_poly (p d Y B : ℕ) (y : Fin (Y+1)) (hp : p≤B+1)
    (hd : d≤B) (hy : Y≤B) :
    (archiveQuery p d Y y).file.length ≤ 5*(B+1)^4 := by
  let L := B+1
  have hY : Y+1≤L := Nat.succ_le_succ hy
  have hD : d+1≤L := Nat.succ_le_succ hd
  have hLp : 0<L := Nat.succ_pos _
  have hK : Y+1+1≤2*L := by omega
  have a : (Y+1)*((d+1)*p)*(Y+1+1) ≤ L*(L*L)*(2*L) :=
    Nat.mul_le_mul (Nat.mul_le_mul hY (Nat.mul_le_mul hD hp)) hK
  have b : L ≤ L^4 := by
    calc
      L = L*1 := by simp
      _ ≤ L*(L^3) := Nat.mul_le_mul_left L (Nat.pow_pos hLp)
      _ = L^4 := by ring
  calc
    _ = 2*(Y+1)+(Y+1)*((d+1)*p)*(Y+1+1)+1 := archive_size p d Y y
    _ ≤ 2*L+L*(L*L)*(2*L)+1 := Nat.add_le_add_right
      (Nat.add_le_add (Nat.mul_le_mul_left 2 hY) a) 1
    _ = 2*L+2*L^4+1 := by ring
    _ ≤ 5*L^4 := by omega

#print axioms archive_shared
#print axioms archive_poly
end SharpETH.Compact.TrackedTable