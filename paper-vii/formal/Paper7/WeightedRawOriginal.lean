import Paper7.WeightedRawWriter

/-! One raw-input execution of M1.  The same output is decoded, counted, and
costed.  The certificates retain separate bit-field parsing, syntax visits,
binary naming and final bit emission, rather than identifying output length
with running time. -/

namespace Paper7.WeightedRaw.Original
open BitStream DefinitionalCNF SharedCircuit
open scoped BigOperators

def output (p : Input) : Writer.Run :=
  let c := Build.nand p
  Writer.produce p c.body c.output

theorem output_eq (p : Input) :
    (output p).tape = SerializedWeights.code (width p) (value p) p.2 := by
  rw [output,Writer.produced]
  let view (b : BooleanExpressions.Built (WeightedCNF.Input (width p)) 0) : Tape :=
    IndexedCNF.produce (SerializedWeights.inputs (width p)) (@gateClauses _) b.body b.output
  exact congrArg view (Build.nand_exact p)

def translate (xs : Tape) : Option Tape :=
  match (Reader.input xs).1 with
  | some (p,[]) => some (output p).tape
  | _ => none

theorem translated (p : Input) : translate (file.bits p) = some (output p).tape := by
  rw [translate,(Reader.original p).1]

theorem exact_count (p : Input) :
    let c := SerializedWeights.buildSource (width p) (value p) p.2
    let data := IndexedCNF.data (SerializedWeights.inputs (width p)) c.length
      (SerializedWeights.target (width p) (value p) p.2)
    IndexedCNF.file.parse (output p).tape = some (data,[]) ∧
    (output p).tape.length ≤ IndexedCNF.bound (p.1.length+totalWidth p)
      (SerializedWeights.budget (width p) p.2) (3*SerializedWeights.budget (width p) p.2+1) ∧
    Nat.card {x : Fin data.1 ⊕ Fin data.2.1 → Bool // Holds data.2.2 x} =
      ∑x : WeightedCNF.Models p.2, ∏i, value p i (x.val i) := by
  rw [output_eq]
  exact SerializedWeights.binary_reduction (width p) (value p) p.2 (value_legal p)

theorem dimensions (p : Input) :
    Writer.inputCount p ≤ (file.bits p).length ∧
    (∀i, width p i ≤ (file.bits p).length) ∧
    (Build.nand p).length ≤ 46*(file.bits p).length := by
  have h := size_lower p
  unfold scale at h
  refine ⟨by unfold Writer.inputCount; omega,?_,(Build.nand_work p).1⟩
  intro i
  have e : width p i ≤ totalWidth p := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem binary_fields (p : Input) :
    (∀i : Fin p.1.length, i.val < (file.bits p).length+1) ∧
    (∀i (j : Fin (width p i)), j.val < (file.bits p).length+1) ∧
    (∀j : Fin (Build.nand p).length, j.val < 46*(file.bits p).length+1) ∧
    (∀i b, value p i b < 2^((file.bits p).length)) := by
  have h := dimensions p
  have r : p.1.length≤(file.bits p).length := by
    have a := size_lower p; unfold scale at a; omega
  refine ⟨fun i => by have a := i.isLt; omega,fun i j => by have a := j.isLt; have b := h.2.1 i; omega,
    fun j => by have a := j.isLt; omega,?_⟩
  intro i b
  exact (value_legal p i b).trans_le (Nat.pow_le_pow_right (by decide) (h.2.1 i))

theorem writer_polynomial (p : Input) :
    (output p).work ≤ 2000000*((file.bits p).length+2)^3 := by
  let N := (file.bits p).length
  let S := N+2
  let n := (Build.nand p).length
  let m := Writer.inputCount p
  let W := addressWidth n
  let A := Writer.addressBudget p W
  let G := Writer.gateBudget p W
  have h := dimensions p
  have hn : n≤46*N := h.2.2
  have hm : m≤N := h.1
  have hr : p.1.length+1≤S := by
    have a := size_lower p; unfold scale at a; dsimp only [N,S]; omega
  have hw : W≤46*N := (Addresses.width_le n).trans hn
  have hi : Writer.inputWidth p≤N := (Addresses.width_le m).trans hm
  have ha : A≤2400*S^2 := by
    unfold A Writer.addressBudget
    dsimp only [S] at hr ⊢
    nlinarith
  have hg : G≤23000*S^2 := by
    change 9*A+9*W+49≤_
    dsimp only [S] at ha ⊢
    nlinarith
  have ng : n*G≤1058000*S^3 := by
    calc
      _ ≤ (46*S)*(23000*S^2) := Nat.mul_le_mul (by dsimp [S]; omega) hg
      _ = _ := by ring
  have nh : 30*(n+2)^2≤69120*S^2 := by
    have a : n+2≤48*S := by dsimp [S]; omega
    nlinarith [Nat.pow_le_pow_left a 2]
  have mh : 30*(m+2)^2≤30*S^2 := by
    have a : m+2≤S := by dsimp [S]; omega
    exact Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left a 2)
  have tail : 3*A+W+19≤7265*S^2 := by
    dsimp only [S] at ha ⊢
    nlinarith
  have result := Writer.produce_work p (Build.nand p).body (Build.nand p).output
  change (output p).work≤n*G+3*A+30*(n+2)^2+30*(m+2)^2+W+19 at result
  have ss : S^2≤S^3 := by
    have a := Nat.le_mul_of_pos_right (S^2) (show 0<S by dsimp [S]; omega)
    simpa only [pow_succ] using a
  change (output p).work≤2000000*S^3
  nlinarith

theorem raw_certificate (p : Input) :
    translate (file.bits p) = some (output p).tape ∧
    (Reader.input (file.bits p)).2 ≤ 16*(file.bits p).length*((file.bits p).length+1) ∧
    (Build.expression p).nodes ≤ 46*(file.bits p).length ∧
    (Build.nand p).visits ≤ 46*(file.bits p).length ∧
    (output p).work ≤ 2000000*((file.bits p).length+2)^3 :=
  ⟨translated p,(Reader.original p).2,(Build.nand_work p).2.2,
    (Build.nand_work p).2.1,writer_polynomial p⟩

end Paper7.WeightedRaw.Original
#print axioms Paper7.WeightedRaw.Original.exact_count
#print axioms Paper7.WeightedRaw.Original.binary_fields
#print axioms Paper7.WeightedRaw.Original.raw_certificate
