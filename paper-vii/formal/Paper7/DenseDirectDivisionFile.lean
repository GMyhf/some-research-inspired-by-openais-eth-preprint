import Paper7.DenseDirectWordIO
import Paper7.DenseDirectInverse
import Paper7.MainUniformCorrectionNumbers

/-! Uniform one-layer normalized marginal contraction. The only
nonunit word map on a nonempty graph is the initial common b-bit
window. Newton's inverse iterator has logarithmically many rounds. -/
noncomputable section
namespace Paper7.DenseMarginalFile.Request
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open FinitePrecision (Word)
attribute [local irreducible] Computes Prints

variable (x : Request)
def inset := min x.b x.B
def direct := x.graph.convert x.r x.r_pos (divided x.graph.width x.inset)
def inverseJob : Newton.Job := ⟨x.r,x.r_pos,x.direct.V⟩
def directValue : ℤ := x.direct.U * Newton.iter x.direct.V (Newton.rounds x.r)
def directWord := appendZeros x.B x.r (x.directValue : Word x.r)

theorem direct_file : Computes file (Graph.file ∘ direct) := by
  let ctx := fun x : Request => pair (tally x.inset) (tally x.r)
  have offset : N file inset := Corrections.min_ (copy file).computes.first b_file
  apply graph_conversion graph r r_pos (fun x => divided x.graph.width x.inset) ctx (copy file).computes.second r_file
    (offset.both r_file)
  apply window_file (fun x : Request => x.graph.width) inset r
  intro x
  exact (Nat.add_le_add_right (min_le_right ..) x.r).trans_eq x.reassemble

theorem direct_value_file : Words.Out file r directValue := by
  have pair_ := direct_file.then_ (Graph.pair_file.reindex direct)
  have one_ := Words.nat_word file r (fun _ => 1) (fun x => Nat.one_lt_two_pow x.r_pos.ne') r_file (const file 1)
  have two_ : Words.Out file r (fun _ => 2) := Words.arithmetic file r _ _ .add one_ one_
  have steps := Schedule.log_ file (fun x => x.r+1) (fun _ => Nat.succ_pos _) (plus r_file (const file 1))
  have arg : Computes file (Newton.Job.file ∘ inverseJob) :=
    r_file.both (steps.both (pair_.second.both (two_.both one_)))
  exact Words.arithmetic file r _ _ .mul pair_.first (arg.then_ (Newton.Job.computed.reindex inverseJob))

theorem direct_output_file : Computes file (fun x => NativeBinary.encode (x.B+x.r) x.directWord) :=
  scale_file B r directValue b_file direct_value_file

theorem direct_tables (S : x.SideOf) (size_ : S.vertices ≤ x.D) :
    (S.convert x.r (divided x.graph.width x.inset)).tables = x.normalized S := by
  funext v t
  have live := (Nat.zero_le _).trans_lt (v.isLt.trans_le size_)
  have small : x.inset = x.b := min_eq_left (Nat.le_mul_of_pos_right x.b live)
  change divided x.graph.width x.inset (S.tables v t) = _
  rw [small]
  rfl

theorem direct_correct (h : x.Promise) :
    NativeBinary.encode (x.B+x.r) x.directWord = NativeBinary.encode x.graph.width (x.Z : Word x.graph.width) := by
  let l := x.graph.left.owner
  let u := x.graph.right.owner
  let T := x.normalized x.graph.left
  let W := x.normalized x.graph.right
  let φ := Int.castRingHom (Word x.r)
  have eqL : x.direct.left.tables = T := x.direct_tables _ (Nat.le_add_right ..)
  have eqR : x.direct.right.tables = W := x.direct_tables _ (Nat.le_add_left ..)
  have de : x.direct.V = denominator l u T W := congrArg₂ (denominator l u) eqL eqR
  have nu : x.direct.U = numerator l u T W := congrArg₂ (numerator l u) eqL eqR
  have nd : φ x.direct.U = φ x.direct.V * φ (partition l u T W) := by
    rw [de,nu,map_numerator,map_denominator,map_partition]
    exact marginal_contraction l u _ _ (x.product_at _ (Nat.le_add_right ..) h.left)
      (x.product_at _ (Nat.le_add_left ..) h.right) h.left.incident h.right.incident
  have odd : Odd x.direct.V := de ▸ odd_denominator l u T W h.left.odd h.right.odd
  have inv : φ x.direct.V * φ (Newton.iter x.direct.V (Newton.rounds x.r)) = 1 := by
    rw [← map_mul]; exact Newton.inverse x.r x.direct.V odd
  have quotient : φ x.directValue = φ (partition l u T W) := by
    change φ (x.direct.U * _) = _
    rw [map_mul,nd,mul_right_comm,inv,one_mul]
  let highZ := partition l u x.high.left.tables x.high.right.tables
  have scaled : highZ = (2 : ℤ)^x.B * partition l u T W := by
    have hl := x.high_tables _ h.left
    have hr := x.high_tables _ h.right
    change partition l u (x.graph.left.convert x.P (lifted x.graph.width)).tables
      (x.graph.right.convert x.P (lifted x.graph.width)).tables = _
    rw [← hl,← hr,partition_scale,← pow_mul]
    simp only [Fintype.card_fin]
    rfl
  have out : x.directWord = (highZ : Word (x.B+x.r)) := by
    change appendZeros x.B x.r (φ x.directValue) = _
    rw [quotient]
    exact (appendZeros_cast _ _ _).trans (congrArg (fun z : ℤ => (z : Word (x.B+x.r))) scaled.symm)
  calc NativeBinary.encode (x.B+x.r) x.directWord = NativeBinary.encode (x.B+x.r) (highZ : Word (x.B+x.r)) := congrArg _ out
       _ = NativeBinary.encode x.graph.width (highZ : Word x.graph.width) := congrArg (fun n => NativeBinary.encode n (highZ : Word n)) x.reassemble
       _ = _ := congrArg (NativeBinary.encode _) x.high_partition

theorem direct_complete : Computes (fun x : Promised => x.val.file)
    (fun x => NativeBinary.encode x.val.graph.width (x.val.Z : Word x.val.graph.width)) :=
  (direct_output_file.reindex Subtype.val).congr (fun x => x.val.direct_correct x.property)

end Paper7.DenseMarginalFile.Request
#print axioms Paper7.DenseMarginalFile.Request.direct_complete
