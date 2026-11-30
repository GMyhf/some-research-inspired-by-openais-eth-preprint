import Paper7.DenseLateDivisionFile

/-! Correctness on the original modular promise for the ordinary file
machine. Divisibility and modular rank one are semantic promises about
its p-bit input. No rational rank hypothesis enters the evaluator. -/
noncomputable section
namespace Paper7.DenseMarginalFile.Request
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open FinitePrecision (Word)
open scoped BigOperators
attribute [local irreducible] Computes Prints

variable (x : Request)
abbrev SideOf := Side x.graph.edges x.graph.colors x.graph.width
def normalized (S : x.SideOf) : Tables S.owner (Fin x.graph.colors) ℤ :=
  fun v t => lifted x.graph.width (S.tables v t) / (2 : ℤ) ^ x.b

def Z := partition x.graph.left.owner x.graph.right.owner x.graph.left.tables x.graph.right.tables

structure LocalPromise (S : x.SideOf) : Prop where
  incident : ∀ v, 0 < Fintype.card (Ports S.owner v)
  multiple : ∀ v t, (2 : ℤ) ^ x.b ∣ lifted x.graph.width (S.tables v t)
  product : ∀ v, ProductTable (mapTables S.owner (Int.castRingHom (Word (x.graph.width - x.b))) (x.normalized S) v)
  odd : ∀ v, Odd (total (x.normalized S v))

structure Promise : Prop where
  left : x.LocalPromise x.graph.left
  right : x.LocalPromise x.graph.right

theorem product_at (S : x.SideOf) (size_ : S.vertices ≤ x.D) (valid : x.LocalPromise S) (v : Fin S.vertices) :
    ProductTable (mapTables S.owner (Int.castRingHom (Word x.r)) (x.normalized S) v) := by
  have alive : 0 < x.D := (Nat.zero_le _).trans_lt (v.isLt.trans_le size_)
  have ge : x.b ≤ x.B := Nat.le_mul_of_pos_right _ alive
  have cap : x.r ≤ x.graph.width - x.b := Nat.sub_le_sub_left ge _
  let φ := FinitePrecision.narrow cap
  obtain ⟨c, f, eq_⟩ := valid.product v
  refine ⟨φ c, fun j a => φ (f j a), ?_⟩
  intro t
  have h := congrArg φ (eq_ t)
  simpa only [mapTables, Int.coe_castRingHom, map_intCast, map_mul, map_prod] using h

theorem high_tables (S : x.SideOf) (valid : x.LocalPromise S) :
    scaleTables S.owner ((2 : ℤ)^x.b) (x.normalized S) = (S.convert x.P (lifted x.graph.width)).tables := by
  funext v t
  change (2 : ℤ) ^ x.b * (lifted x.graph.width (S.tables v t) / (2 : ℤ)^x.b) = lifted x.graph.width (S.tables v t)
  rw [mul_comm, Int.ediv_mul_cancel (valid.multiple v t)]

theorem original_words (S : x.SideOf) :
    mapTables S.owner (Int.castRingHom (Word x.graph.width)) (S.convert x.P (lifted x.graph.width)).tables =
    mapTables S.owner (Int.castRingHom (Word x.graph.width)) S.tables := by
  funext v t
  change (((((S.tables v t : ℤ) : Word x.graph.width).val : ℕ) : ℤ) : Word x.graph.width) = _
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  rfl

theorem high_partition :
    ((partition x.graph.left.owner x.graph.right.owner x.high.left.tables x.high.right.tables : ℤ) : Word x.graph.width) =
    (x.Z : Word x.graph.width) := by
  let φ := Int.castRingHom (Word x.graph.width)
  change φ (partition x.graph.left.owner x.graph.right.owner _ _) = φ (partition x.graph.left.owner x.graph.right.owner _ _)
  rw [map_partition,map_partition]
  exact congrArg₂ (partition x.graph.left.owner x.graph.right.owner) (x.original_words _) (x.original_words _)

private def certifiedAt (b r D m : ℕ) (U V Z : ℤ) : Prop :=
  let a := b * (2*m - D)
  let p := b*D + r
  let N := U * (blend ((2:ℤ)^a) V r).1
  2^(a*r) ∣ (N : Word (a*r+p)).val ∧ FinitePrecision.publicShift p (a*r) (N : Word (a*r+p)) = (Z : Word p)

theorem exact (valid : x.Promise) : 2 ^ x.loss ∣ (x.numeratorWord : Word x.P).val ∧
    x.output = (x.Z : Word x.graph.width) := by
  have certified := late_word_contraction x.graph.left.owner x.graph.right.owner x.b x.r valid.left.incident
    valid.right.incident (x.normalized x.graph.left) (x.normalized x.graph.right)
    (x.product_at _ (Nat.le_add_right _ _) valid.left) (x.product_at _ (Nat.le_add_left _ _) valid.right)
    valid.left.odd valid.right.odd
  dsimp only at certified
  rw [x.high_tables x.graph.left valid.left,x.high_tables x.graph.right valid.right] at certified
  change certifiedAt x.b x.r (Fintype.card (Fin x.graph.left.vertices) + Fintype.card (Fin x.graph.right.vertices))
    (Fintype.card (Fin x.graph.edges)) x.high.U x.high.V
    (partition x.graph.left.owner x.graph.right.owner x.high.left.tables x.high.right.tables) at certified
  simp only [Fintype.card_fin] at certified
  change 2^x.loss ∣ (x.numeratorWord : Word (x.loss + (x.B + x.r))).val ∧
    FinitePrecision.publicShift (x.B + x.r) x.loss (x.numeratorWord : Word (x.loss + (x.B + x.r))) =
    ((partition x.graph.left.owner x.graph.right.owner x.high.left.tables x.high.right.tables : ℤ) : Word (x.B + x.r)) at certified
  rw [x.reassemble] at certified
  exact ⟨certified.1, certified.2.trans x.high_partition⟩

abbrev Promised := {x : Request // x.Promise}

theorem complete : Computes (fun x : Promised => x.val.file)
    (fun x => NativeBinary.encode x.val.graph.width (x.val.Z : Word x.val.graph.width)) ∧
    ∀ x : Promised, 2 ^ x.val.loss ∣ (x.val.numeratorWord : Word x.val.P).val := by
  refine ⟨(result_file.reindex Subtype.val).congr (fun x => congrArg (NativeBinary.encode _) (x.val.exact x.property).2),
    fun x => (x.val.exact x.property).1⟩

end Paper7.DenseMarginalFile.Request
#print axioms Paper7.DenseMarginalFile.Request.complete
