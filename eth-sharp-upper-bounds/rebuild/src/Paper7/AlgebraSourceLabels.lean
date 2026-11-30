import Paper7.MainLayoutBalance
import Paper7.AlgebraClassFilling

/-! The collision estimate and the source's class parity are derived
for the genuine two-port subdivision graph. No promised balanced
word assignment is required. -/

namespace Paper7.SourceLabels

open MainAverage MainLayout SourceFilling Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {T A V U E:Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [Inhabited A]
  [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Fintype E]

omit [DecidableEq T] [Fintype A] [Inhabited A] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] in
theorem class_mass (v:E→V) (c:E→U) (a:V→T→A) (d:U→T→A) (r s:T→A) :
    mass (joint v c a d) (fun t=>(r t,s t))=load (a ∘ v) (d ∘ c) r s := by
  rw [mass_card,load]
  apply Nat.cast_inj.mpr
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  constructor
  · intro e
    exact ⟨funext (fun t=>congrArg Prod.fst (congrFun e t)),funext (fun t=>congrArg Prod.snd (congrFun e t))⟩
  · rintro ⟨hr,hc⟩
    change a (v i)=r at hr;change d (c i)=s at hc
    subst r;subst s;rfl

theorem choose_labels (v:E→V) (c:E→U) (d:ℕ)
    (lv:∀x,Fintype.card {j:E // v j=x}≤d) (lc:∀x,Fintype.card {j:E // c j=x}≤d) :
    ∃α:V→T→A,∃δ:U→T→A,∀r s:T→A,
      ((load (α ∘ v) (δ ∘ c) r s:ℚ)-(Fintype.card E:ℚ)/Fintype.card (Label T A))^2≤
        2*Fintype.card E*d := by
  obtain ⟨p,sel⟩:=exists_le_mean (fun p:Scenarios T A V U=>energy (joint v c p.1 p.2))
  have e:=sel.trans (incidence_energy v c d d lv lc)
  refine ⟨p.1,p.2,fun r s=>?_⟩
  rw [←class_mass]
  exact (energy_term (joint v c p.1 p.2) (fun t=>(r t,s t))).trans (e.trans_eq (by push_cast;ring))

theorem small_class {x H M D Δ:ℕ} (_hD:0<D)
    (collision:((x:ℚ)-M/D)^2≤2*M*Δ)
    (density:(M:ℚ)/D≤H/48) (sparsity:(2:ℚ)*M*Δ<((H:ℚ)/24)^2) :
    16*x<H := by
  have hg : ((x:ℚ)-M/D)^2<((H:ℚ)/24)^2:=collision.trans_lt sparsity
  have diff : (x:ℚ)-M/D<(H:ℚ)/24 := by
    by_contra! h
    have hh : (0:ℚ)≤(H:ℚ)/24:=div_nonneg (Nat.cast_nonneg _) (by norm_num)
    nlinarith only [hg,mul_nonneg (sub_nonneg.mpr h) (add_nonneg (hh.trans h) hh)]
  exact_mod_cast (show (16:ℚ)*x<H by linarith)

omit [Inhabited A] [DecidableEq U] in
theorem column_parity (v:U×Bool→T→A) (c:U→T→A) (s:T→A) :
    Even (∑r:T→A,load v (fun e=>c e.1) r s) := by
  simp_rw [load_sum]
  rw [sum_comm,Fintype.sum_prod_type]
  have localSum (u:U) (b:Bool) :
      (∑r:T→A,if v (u,b)=r ∧ c u=s then 1 else 0)=(if c u=s then 1 else 0:ℕ) := by
    by_cases e:c u=s <;> simp [e]
  simp_rw [localSum]
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,←mul_sum]
  exact ⟨∑u:U,if c u=s then 1 else 0,by omega⟩

#print axioms choose_labels
#print axioms small_class
#print axioms column_parity

end Paper7.SourceLabels
