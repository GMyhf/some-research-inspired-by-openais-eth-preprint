import Paper7.WilliamsIKWProtocolGrid
import Paper7.MainUniformWordFold
import Paper7.MainUniformSumDispatch

/-! Ordinary polynomial-time arithmetic for the scale and for evaluation of
a grid transcript at any supplied integer. Every product, sum, comparison
and indexed access uses a physical word-file machine. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Grid.Machine
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open Finset
variable {α : Type} {s : α → Files.Word} {w d : α → ℕ}
abbrev Rows (d : α → ℕ) := Item (fun x => d x + 1)
abbrev row (s : α → Files.Word) (d : α → ℕ) : Rows d → Files.Word := key s
structure Format (s : α → Files.Word) (w d : α → ℕ) : Prop where
  width : N s w
  degree : N s d
  positive : ∀x, 0<w x
  room : ∀x, d x<2^w x

theorem Format.lift (F : Format s w d) : Format (row s d) (w∘Sigma.fst) (d∘Sigma.fst) :=
  ⟨(source s _).then_ (F.width.reindex Sigma.fst), (source s _).then_ (F.degree.reindex Sigma.fst),
    fun x => F.positive x.1, fun x => F.room x.1⟩
theorem Format.one_ (F : Format s w d) : Words.Out s w (fun _=>1) :=
  Words.nat_word s w (fun _=>1) (fun x=>Nat.pow_le_pow_right (by decide : 0<2) (F.positive x)) F.width (const s 1)
theorem Format.node_ (F : Format s w d) (j : (x:α) → Node (d x)) (idx : N s (fun x=>(j x).val)) :
    Words.Out s w (fun x=>point (j x)) :=
  Words.nat_word s w (fun x=>(j x).val) (fun x=>(Nat.le_of_lt_succ (j x).isLt).trans_lt (F.room x)) F.width idx

theorem skip_product {d : ℕ} (j : Node d) (f : Node d → ℤ) :
    (∏i, if i=j then (1:ℤ) else f i)=∏i∈univ.erase j, f i := by
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j), if_pos rfl, mul_one]
  exact prod_congr rfl (fun i hi => if_neg (mem_erase.mp hi).1)

theorem apart (F : Format s w d) (j : (x:α) → Node (d x)) (idx : N s (fun x=>(j x).val))
    (f : (x:α) → Node (d x) → ℤ) (bits : Words.Out (row s d) (w∘Sigma.fst) (fun i=>f i.1 i.2)) :
    Words.Out s w (fun x=>∏i∈univ.erase (j x),f x i) := by
  let E := F.lift
  let g := fun (x:α) (i:Node (d x)) => if i=j x then (1:ℤ) else f x i
  have selected : Words.Out (row s d) (w∘Sigma.fst) (fun i=>g i.1 i.2) := by
    have flag := equals (ordinal s (fun x=>d x+1)) ((source s _).then_ (idx.reindex Sigma.fst))
    apply (Loops.choose flag E.one_ bits).congr
    intro i; simp only [g,decide_eq_true_eq,Fin.val_inj]; split <;> rfl
  apply (Words.Fold.apply_ s w (fun x=>d x+1) g true F.positive (fun _=>Nat.succ_pos _)
    F.width (plus F.degree (const s 1)) selected).congr
  intro x; simp only [if_true,g,skip_product]

theorem kernel_ (F : Format s w d) (j : (x:α) → Node (d x)) (idx : N s (fun x=>(j x).val))
    (z : α → ℤ) (input : Words.Out s w z) : Words.Out s w (fun x=>kernel (j x) (z x)) := by
  let E := F.lift
  have v := (source s (fun x=>d x+1)).then_ (input.reindex Sigma.fst)
  have i : Words.Out (row s d) (w∘Sigma.fst) (fun a=>point a.2) := E.node_ Sigma.snd (ordinal s _)
  exact apart F j idx (fun x i=>z x-point i) (Words.arithmetic _ _ _ _ .sub v i)

theorem denominator_ (F : Format s w d) (j : (x:α) → Node (d x)) (idx : N s (fun x=>(j x).val)) :
    Words.Out s w (fun x=>denominator (j x)) :=
  kernel_ F j idx _ (F.node_ j idx)
theorem weight_ (F : Format s w d) (j : (x:α) → Node (d x)) (idx : N s (fun x=>(j x).val)) :
    Words.Out s w (fun x=>weight (j x)) :=
  apart F j idx _ (denominator_ F.lift Sigma.snd (ordinal s _))
theorem scale_ (F : Format s w d) : Words.Out s w (fun x=>scale (d x)) :=
  Words.Fold.apply_ s w (fun x=>d x+1) (fun _ i=>denominator i) true F.positive (fun _=>Nat.succ_pos _)
    F.width (plus F.degree (const s 1)) (denominator_ F.lift Sigma.snd (ordinal s _))

theorem evaluated (F : Format s w d) (v : (x:α)→Node (d x)→ℤ) (z : α→ℤ)
    (bits : Words.Out (row s d) (w∘Sigma.fst) (fun i=>v i.1 i.2)) (at_ : Words.Out s w z) :
    Words.Out s w (fun x=>value (v x) (z x)) := by
  let E := F.lift
  have k := kernel_ E Sigma.snd (ordinal s _) (z∘Sigma.fst) ((source s _).then_ (at_.reindex Sigma.fst))
  have term := Words.arithmetic (row s d) (w∘Sigma.fst) (fun j=>v j.1 j.2*weight j.2)
    (fun j=>kernel j.2 (z j.1)) .mul (Words.arithmetic _ _ _ _ .mul bits (weight_ E Sigma.snd (ordinal s _))) k
  exact Words.Fold.apply_ s w (fun x=>d x+1) (fun x i=>v x i*weight i*kernel i (z x)) false F.positive
    (fun _=>Nat.succ_pos _) F.width (plus F.degree (const s 1)) term
end Paper7.WilliamsIKW.SumCheck.Grid.Machine
#print axioms Paper7.WilliamsIKW.SumCheck.Grid.Machine.evaluated
#print axioms Paper7.WilliamsIKW.SumCheck.Grid.Machine.scale_
