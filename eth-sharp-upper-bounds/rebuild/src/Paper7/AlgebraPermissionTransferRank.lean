import Paper7.AlgebraPermissionTransferDensity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-! The literal integer matrix rows span evaluation at the identity on
all four-entry forms of degree h. The coefficients are independent of
the input formula and of every oracle answer. -/
namespace Paper7.PermissionTransferRank
open Finset MvPolynomial PermissionTransferLine PermissionTransferGrid PermissionTransferAxis
open scoped Classical BigOperators
abbrev Entry:=Fin 4
abbrev Col (h:ℕ):=Sym Entry h
abbrev Sample (h:ℕ):=Fin (h+1)×Fin (h+1)×Fin (h+1)
def point {h:ℕ} (s:Sample h):M:=grid s.1.val s.2.1.val s.2.2.val
noncomputable def expn {h:ℕ} (c:Col h):Entry→₀ℕ:=((Sym.equivNatSum Entry h) c).val

theorem exponent {h:ℕ} (c:Col h):(∑j:Entry,expn c j)=h:=by
  have e:=((Sym.equivNatSum Entry h) c).property
  change (expn c).sum (fun _=>id)=h at e
  rw [Finsupp.sum_fintype (expn c) (fun _=>id) (fun _=>rfl)] at e;exact e

theorem injection (h:ℕ):Function.Injective (expn (h:=h)):=Subtype.val_injective.comp (Sym.equivNatSum Entry h).injective

noncomputable def row {h:ℕ} (A:M) (m:Col h):ℚ:=∏i:Entry,flat A i^expn m i
noncomputable def form {h:ℕ} (c:Col h→ℚ):MvPolynomial Entry ℚ:=∑m:Col h,monomial (expn m) (c m)

theorem coeff_at {h:ℕ} (c:Col h→ℚ) (m:Col h):coeff (expn m) (form c)=c m:=by
  classical
  simp [form,coeff_sum,coeff_monomial,(injection h).eq_iff]

theorem homogeneous {h:ℕ} (c:Col h→ℚ):Hom (form c) h:=by
  intro t mem
  by_contra ne
  have bad (u:Col h):expn u≠t:=by rintro rfl;exact ne (exponent u)
  have hz:coeff t (form c)=0:=by simp [form,coeff_sum,coeff_monomial,bad]
  exact (mem_support_iff.mp mem) hz

theorem value {h:ℕ} (c:Col h→ℚ) (A:M):eval (flat A) (form c)=∑m:Col h,c m*row A m:=by
  simp only [form,map_sum,eval_monomial]
  apply sum_congr rfl;intro m _;congr 1;exact Finsupp.prod_fintype _ _ (fun _=>pow_zero _)

theorem columns (h:ℕ):LinearIndependent ℚ (fun m:Col h=>fun s:Sample h=>row (point s) m):=by
  rw [Fintype.linearIndependent_iff];intro c eq m
  have zero (a b d:Fin (h+1)):eval (flat (grid a.val b.val d.val)) (form c)=0:=by
    rw [value];simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,point] using congrFun eq (a,b,d)
  have gone:=PermissionTransferDensity.original (form c) (homogeneous c) zero
  rw [←coeff_at c m,gone,coeff_zero]

theorem recover (h:ℕ):∃θ:Sample h→ℚ,∀m:Col h,∑s:Sample h,θ s*row (point s) m=row 1 m:=by
  have full:=span_flip_eq_top_iff_linearIndependent.mpr (columns h)
  have belongs:row (h:=h) 1∈Submodule.span ℚ (Set.range (fun s:Sample h=>row (point s))):=by
    change _∈Submodule.span ℚ (Set.range (flip (fun m:Col h=>fun s:Sample h=>row (point s) m)))
    rw [full];exact Submodule.mem_top
  obtain ⟨θ,hθ⟩:=(Submodule.mem_span_range_iff_exists_fun ℚ).mp belongs
  exact ⟨θ,fun m=>by simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hθ m⟩

theorem sizes (h:ℕ):Fintype.card (Sample h)=(h+1)^3 ∧ Fintype.card (Col h)=(h+3).choose 3:=by
  constructor
  · simp [Sample,Fintype.card_prod];ring
  · rw [Sym.card_sym_eq_choose,Fintype.card_fin,show 4+h-1=h+3 by omega]
    exact Nat.choose_symm_add

#print axioms columns
#print axioms recover
#print axioms sizes
end Paper7.PermissionTransferRank
