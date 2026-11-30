import Paper7.DenseCreationWords

/-! One creation-time pass produces sufficient integer totals and both
marginals of every Boolean port. These are exact integers recovered
from immutable words, including when the later precision is larger. -/
noncomputable section
namespace Paper7.DenseCreation
open DenseMarginalFile NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open ProductContraction NativeDfsLeaf NativeDfsLeaf.RingFiles
open scoped BigOperators
attribute [local irreducible] Computes Prints

structure SideInput where
  m : ℕ
  p : ℕ
  b : ℕ
  valid : 0<p
  side : Side m 2 p
namespace SideInput
def raw (u : SideInput) : Bank := ⟨u.m,2,u.p,by decide,u.valid,u.side⟩
def params (u : SideInput) : Fin 3→ℕ := ![u.p,u.b,u.m]
def source (u : SideInput) := pair (tuple u.params) u.raw.file
def H (u : SideInput) := u.p+u.m+1
def cut (u : SideInput) (z : ℤ) := divided u.p u.b z
def normalized (u : SideInput) := u.raw.convert u.H (Nat.zero_lt_succ _) u.cut
def total_ (u : SideInput) (v : Fin u.side.vertices) := total (u.normalized.side.tables v)
def unary (u : SideInput) (e : Fin u.m) (x : Fin 2) := portMarginal u.normalized.side.owner u.normalized.side.tables e x
def vertex (u : SideInput) (v : Fin u.side.vertices) := pair (tally (u.side.arity v)) (scalar u.H (u.total_ v))
def edge (u : SideInput) (j : Fin u.m) := pair (scalar u.H (u.unary j 0)) (scalar u.H (u.unary j 1))
def values (u : SideInput) := pair (Records.serial (List.ofFn u.vertex)) (Records.serial (List.ofFn u.edge))
def archive (u : SideInput) := pair (tuple ![u.H,u.b,u.m,u.side.vertices]) u.values

theorem field_ (j : Fin 3) : N source (fun u => u.params j) := (copy source).first.computes.then_ (tuple_field params j).computes
theorem width : N source H := plus (plus (field_ 0) (field_ 2)) (const source 1)
theorem conversion : Computes source (Bank.file ∘ normalized) := by
  let job := fun u : SideInput => (⟨u.p,u.b,u.H⟩ : Window)
  have hdr : Computes source (Window.head ∘ job) := by
    apply NativeValueOracle.Capped.totalize (field_ 0) |>.both ((NativeValueOracle.Capped.totalize (field_ 1)).both
      ((NativeValueOracle.Capped.totalize width).both (constant source []))) |>.computes
  exact bank_conversion raw H (fun _ => Nat.zero_lt_succ _) cut (Window.head ∘ job) (copy source).computes.second width hdr
    (Window.exact_word.reindex (fun z : SideInput×ℤ => (job z.1,z.2)))

theorem computed : Computes source archive := by
  let stage := fun u : SideInput => pair (tuple u.params) u.normalized.file
  have prepare : Computes source stage := (copy source).computes.first.both conversion
  apply prepare.then_
  let n := fun u : SideInput => u.side.vertices
  have c := (copy stage).computes
  have par (j : Fin 3) := c.first.then_ (tuple_field params j).computes
  have width_ : N stage H := plus (plus (par 0) (par 2)) (const stage 1)
  have n_ : N stage n := c.second.first
  have srcv := SumDispatch.source stage n
  have srce := SumDispatch.source stage SideInput.m
  have rawv := srcv.then_ (c.second.reindex Sigma.fst)
  have rawe := srce.then_ (c.second.reindex Sigma.fst)
  let vs := fun z : SumDispatch.Item n => z.1.normalized
  let es := fun z : SumDispatch.Item SideInput.m => z.1.normalized
  have idxv := SumDispatch.ordinal stage n
  have idxe := SumDispatch.ordinal stage SideInput.m
  have arity_ := (Bank.table_file vs Sigma.snd rawv idxv).second.first
  have sum_ := Bank.total_file vs Sigma.snd rawv idxv
  have unary_ (i : Fin 2) := Bank.marginal_file es Sigma.snd (fun _ => i) rawe idxe (const _ i.val)
  have vert := Records.table stage n vertex n_ (arity_.both sum_)
  have edges := Records.table stage SideInput.m edge (par 2) ((unary_ 0).both (unary_ 1))
  have head_ := width_.both ((par 1).both ((par 2).both (n_.both (constant stage []).computes)))
  exact head_.both (vert.both edges)

theorem degree_le (u : SideInput) (v : Fin u.side.vertices) : u.side.arity v ≤ u.m := by
  let embed := fun j : Fin (u.side.arity v) => u.side.port.symm ⟨v,j⟩
  have inj : Function.Injective embed := fun j k h => eq_of_heq (Sigma.mk.inj (u.side.port.symm.injective h)).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem nonnegative (u : SideInput) (z : ℤ) : 0≤u.cut z := Int.ediv_nonneg (show (0:ℤ)≤((z:FinitePrecision.Word u.p).val:ℕ) by positivity) (by positivity)
theorem entry_le (u : SideInput) (z : ℤ) : u.cut z < (2:ℤ)^u.p := by
  have h := ZMod.val_lt (z : FinitePrecision.Word u.p)
  have div := Nat.div_le_self ((z:FinitePrecision.Word u.p).val) (2^u.b)
  change ((↑(z:FinitePrecision.Word u.p).val:ℤ)/(2:ℤ)^u.b) < _
  exact_mod_cast (div.trans_lt h)

theorem integer_sizes (u : SideInput) (v : Fin u.side.vertices) :
    0≤u.total_ v ∧ u.total_ v ≤ (2:ℤ)^(u.p+u.side.arity v) := by
  rw [total_,u.normalized.side.total_eq]
  let f := fun a : Fin (u.side.arity v) → Fin 2 => u.cut (u.side.value v a)
  change 0≤∑ a,f a ∧ (∑ a,f a)≤_
  refine ⟨Finset.sum_nonneg (fun a _ => u.nonnegative _),?_⟩
  calc (∑ a,f a) ≤ ∑ _ : Fin (u.side.arity v) → Fin 2,(2:ℤ)^u.p :=
         Finset.sum_le_sum (fun a _ => (u.entry_le _).le)
       _ = _ := by simp [pow_add,mul_comm]

theorem unary_sizes (u : SideInput) (j : Fin u.m) (a : Fin 2) :
    0≤u.unary j a ∧ u.unary j a ≤ u.total_ (u.side.owner j) := by
  rw [unary,portMarginal,marginal,total_,total]
  constructor
  · apply Finset.sum_nonneg;intro x _;split_ifs;exact u.nonnegative _;rfl
  · apply Finset.sum_le_sum;intro x _;split_ifs;exact le_rfl;exact u.nonnegative _

theorem total_fits (u : SideInput) (v : Fin u.side.vertices) : u.total_ v < (2:ℤ)^u.H := by
  apply (u.integer_sizes v).2.trans_lt
  apply pow_lt_pow_right₀ (by decide : (1:ℤ)<2)
  have h := u.degree_le v;dsimp only [H];omega

theorem unary_fits (u : SideInput) (j : Fin u.m) (a : Fin 2) : u.unary j a < (2:ℤ)^u.H :=
  (u.unary_sizes j a).2.trans_lt (u.total_fits _)
end SideInput
end Paper7.DenseCreation
#print axioms Paper7.DenseCreation.SideInput.computed
#print axioms Paper7.DenseCreation.SideInput.unary_fits
