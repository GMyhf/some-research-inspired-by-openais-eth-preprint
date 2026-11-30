import Paper7.DenseMarginalTerminal
import Paper7.FinitePrecisionProductEvaluation

/-! The only numerical inputs are the original p-bit entries. The
parameters a,r and the larger word size are calculated from the public
exponent, graph incidences, vertex counts and original precision. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open FinitePrecision (Word)
attribute [local irreducible] Computes Prints

structure Request where
  graph : Graph
  b : ℕ
  usable : b * (graph.left.vertices + graph.right.vertices) < graph.width

namespace Request
def D (x : Request) := x.graph.left.vertices + x.graph.right.vertices
def B (x : Request) := x.b * x.D
def a (x : Request) := x.b * (2 * x.graph.edges - x.D)
def r (x : Request) := x.graph.width - x.B
def loss (x : Request) := x.a * x.r
def P (x : Request) := x.loss + x.graph.width
def file (x : Request) := pair (tally x.b) x.graph.file

theorem r_pos (x : Request) : 0 < x.r := Nat.sub_pos_of_lt x.usable
theorem reassemble (x : Request) : x.B + x.r = x.graph.width := Nat.add_sub_of_le x.usable.le
theorem P_pos (x : Request) : 0 < x.P := Nat.add_pos_right _ x.graph.bits

def high (x : Request) := x.graph.convert x.P x.P_pos (lifted x.graph.width)
def C (x : Request) : ℤ := 2 ^ x.a
def job (x : Request) : BlendJob := ⟨x.P,x.r,x.P_pos,x.r_pos,x.C,x.high.V⟩
def numeratorWord (x : Request) : ℤ := x.high.U * (blend x.C x.high.V x.r).1
def output (x : Request) := FinitePrecision.publicShift x.graph.width x.loss (x.numeratorWord : Word x.P)

theorem d_file : N file D := by
  have src := (copy file).computes.second.second.second.second
  exact plus src.first.first src.second.first

theorem b_file : N file B := mul (copy file).computes.first d_file

theorem a_file : N file a := by
  have src := (copy file).computes
  exact mul src.first (minus (mul (const file 2) src.second.second.second.first) d_file)

theorem r_file : N file r := minus (copy file).computes.second.second.first b_file

theorem loss_file : N file loss := mul a_file r_file

theorem width_file : N file P := plus loss_file (copy file).computes.second.second.first

theorem high_file : Computes file (Graph.file ∘ high) := by
  let ctx := fun x : Request => tally (x.P - x.graph.width)
  apply graph_conversion graph P P_pos (fun x => lifted x.graph.width) ctx (copy file).computes.second width_file
    (minus width_file (copy file).computes.second.second.first)
  exact extend_file (fun x : Request => x.graph.width) P (fun x => Nat.le_add_left _ _)

theorem c_file : Words.Out file P C :=
  pow_word file a P (fun x => by
    have bound := Nat.le_mul_of_pos_right x.a x.r_pos
    exact (show x.a ≤ x.loss from bound).trans_lt (Nat.lt_add_of_pos_right x.graph.bits)) a_file width_file

theorem integral_file : Words.Out file P numeratorWord := by
  let base := fun x : Request => pair (scalar x.P 0) (scalar x.P 1)
  have zero_ := Words.nat_word file P (fun _ => 0) (fun x => Nat.two_pow_pos _) width_file (const file 0)
  have one_ := Words.nat_word file P (fun _ => 1) (fun x => Nat.one_lt_two_pow x.P_pos.ne') width_file (const file 1)
  have init : Computes file base := zero_.both one_
  have pair_ := high_file.then_ (Graph.pair_file.reindex high)
  have input : Computes file (BlendJob.file ∘ job) :=
    width_file.both (r_file.both (c_file.both (pair_.second.both init)))
  have h := input.then_ (BlendJob.computed.reindex job)
  exact Words.arithmetic file P _ _ .mul pair_.first h

theorem result_file : Computes file (fun x => NativeBinary.encode x.graph.width x.output) :=
  shift_file loss (fun x => x.graph.width) numeratorWord loss_file integral_file

end Request
end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.Request.high_file
#print axioms Paper7.DenseMarginalFile.Request.integral_file
#print axioms Paper7.DenseMarginalFile.Request.result_file
