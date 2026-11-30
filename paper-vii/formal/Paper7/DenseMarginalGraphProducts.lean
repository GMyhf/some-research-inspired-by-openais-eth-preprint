import Paper7.DenseMarginalGraph
import Paper7.MainUniformScanEntries

/-! A single ordinary file routine produces the two integer contraction
words from both raw dense banks and all numbered incidences. Empty
edge and vertex products use the ring's actual multiplicative unit. -/
noncomputable section
namespace Paper7.DenseMarginalFile
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers ProductContraction
open scoped BigOperators
attribute [local irreducible] Computes Prints

theorem product_file {α : Type} (s : α → Files.Word) (w n : α → ℕ) (f : (x : α) → Fin (n x) → ℤ)
    (bits : ∀ x, 0 < w x) (width : N s w) (length_ : N s n)
    (item : Words.Out (SumDispatch.key s (n := n)) (w ∘ Sigma.fst) (fun z => f z.1 z.2)) :
    Words.Out s w (fun x => ∏ i, f x i) := by
  let b := fun x => decide (0 < n x)
  apply PermissionBridgeOrdinary.cases_file s _ b (lt_ (const s 0) length_)
  · let x0 := {x : α // b x = false}
    let get : x0 → α := Subtype.val
    have low (x : x0) : n x.val = 0 := Nat.eq_zero_of_not_pos (of_decide_eq_false x.property)
    apply (Words.nat_word (s ∘ get) (w ∘ get) (fun _ => 1) (fun x => Nat.one_lt_two_pow (bits x.val).ne')
      (width.reindex get) (const _ 1)).congr
    intro x
    have inst : IsEmpty (Fin (n x.val)) := by rw [low x]; infer_instance
    simp only [Function.comp_apply, Finset.univ_eq_empty, Finset.prod_empty, Nat.cast_one]
    rfl
  · let x1 := {x : α // b x = true}
    let get : x1 → α := Subtype.val
    let ix := fun z : SumDispatch.Item (n ∘ get) => (⟨z.1.val, z.2⟩ : SumDispatch.Item n)
    exact Words.Fold.apply_ (s ∘ get) (w ∘ get) (n ∘ get) (fun x => f x.val) true
      (fun x => bits x.val) (fun x => of_decide_eq_true x.property)
      (width.reindex get) (length_.reindex get) (item.reindex ix)

theorem power_file {α : Type} (s : α → Files.Word) (w n : α → ℕ) (z : α → ℤ)
    (bits : ∀ x, 0 < w x) (width : N s w) (degree : N s n) (base : Words.Out s w z) :
    Words.Out s w (fun x => z x ^ n x) := by
  let sub := SumDispatch.key s (n := n)
  have source : Computes sub (s ∘ Sigma.fst) := (copy sub).computes.first
  apply (product_file s w n (fun x _ => z x) bits width degree (source.then_ (base.reindex Sigma.fst))).congr
  intro x
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

namespace Bank
theorem denominator_file {α : Type} {s : α → Files.Word} (p : α → Bank)
    (raw : Computes s (file ∘ p)) (width_ : N s (width ∘ p)) :
    Words.Out s (width ∘ p) (fun x => sideDen (p x).side.owner (p x).side.tables) := by
  let vs := fun x => (p x).side.vertices
  let sub := SumDispatch.key s (n := vs)
  let b := fun z : SumDispatch.Item vs => p z.1
  have source : Computes sub (s ∘ Sigma.fst) := (copy sub).computes.first
  have old := source.then_ (raw.reindex Sigma.fst)
  have ix := SumDispatch.ordinal s vs
  have entry := table_file b Sigma.snd old ix
  have deg : N sub (fun z => (b z).side.arity z.2 - 1) := minus entry.second.first (const sub 1)
  have item := power_file sub (width ∘ b) _ _ (fun z => (b z).bits) (source.then_ (width_.reindex Sigma.fst))
    deg (total_file b Sigma.snd old ix)
  apply (product_file s (width ∘ p) vs (fun x v => total ((p x).side.tables v) ^ ((p x).side.arity v - 1)) (fun x => (p x).bits) width_ raw.first item).congr
  intro x
  have card (v : Fin (vs x)) : Fintype.card (Ports (p x).side.owner v) = (p x).side.arity v :=
    (Fintype.card_congr ((p x).side.coord v)).trans (Fintype.card_fin _)
  simp only [sideDen, card]
  rfl
end Bank

structure Graph where
  edges : ℕ
  colors : ℕ
  width : ℕ
  positive : 0 < colors
  bits : 0 < width
  left : Side edges colors width
  right : Side edges colors width

namespace Graph
def leftBank (p : Graph) : Bank := ⟨p.edges,p.colors,p.width,p.positive,p.bits,p.left⟩
def rightBank (p : Graph) : Bank := ⟨p.edges,p.colors,p.width,p.positive,p.bits,p.right⟩
def file (p : Graph) := pair (tally p.colors) (pair (tally p.width) (pair (tally p.edges)
  (pair p.leftBank.file p.rightBank.file)))
def U (p : Graph) := numerator p.left.owner p.right.owner p.left.tables p.right.tables
def V (p : Graph) := denominator p.left.owner p.right.owner p.left.tables p.right.tables

theorem numerator_file : Words.Out file width U := by
  let ekey := SumDispatch.key file (n := edges)
  let colors_ := colors ∘ (Sigma.fst : SumDispatch.Item edges → Graph)
  let keys := SumDispatch.key ekey (n := colors_)
  let origin := fun z : SumDispatch.Item colors_ => z.1.1
  let j := fun z : SumDispatch.Item colors_ => z.1.2
  let a := fun z : SumDispatch.Item colors_ => z.2
  have ctx := (copy keys).computes
  have L := Bank.marginal_file (leftBank ∘ origin) j a ctx.first.first.second.second.second.first
    ctx.first.second ctx.second
  have R := Bank.marginal_file (rightBank ∘ origin) j a ctx.first.first.second.second.second.second
    ctx.first.second ctx.second
  have term := Words.arithmetic keys (width ∘ origin) _ _ .mul L R
  have h := (copy ekey).computes.first
  let f := fun (z : SumDispatch.Item edges) (v : Fin (colors_ z)) =>
    portMarginal z.1.left.owner z.1.left.tables z.2 v * portMarginal z.1.right.owner z.1.right.tables z.2 v
  have sum_ := ScanEntries.add_all ekey (width ∘ Sigma.fst) colors_ f (fun z => z.1.bits)
    h.second.first h.first term
  have src := (copy file).computes
  exact product_file file width edges (fun p i => ∑ v, f ⟨p,i⟩ v) Graph.bits src.second.first src.second.second.first sum_

theorem denominator_file : Words.Out file width V := by
  have src := (copy file).computes
  have L := Bank.denominator_file leftBank src.second.second.second.first src.second.first
  have R := Bank.denominator_file rightBank src.second.second.second.second src.second.first
  exact Words.arithmetic file width _ _ .mul L R

theorem pair_file : Computes file (fun p => pair (NativeBinary.encode p.width (p.U : FinitePrecision.Word p.width))
    (NativeBinary.encode p.width (p.V : FinitePrecision.Word p.width))) := numerator_file.both denominator_file

end Graph
end Paper7.DenseMarginalFile
#print axioms Paper7.DenseMarginalFile.Graph.pair_file
