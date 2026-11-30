import Paper7.MainLayoutPlacement
import Paper7.MainLayoutAverage

/-! The finite collision calculation for MAIN's simultaneous incidence-bin
and real-variable balance. The random sample is the actual product of all
variable and factor label words. Dependence is charged to shared endpoints. -/

namespace Paper7.MainLayout
open scoped BigOperators
open MainAverage

variable {T A V F I : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
variable [Inhabited A] [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype I]

abbrev Scenarios (T A V F:Type) := (V→T→A) × (F→T→A)

omit [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [Inhabited A] [Fintype V]
  [DecidableEq V] [Fintype F] [DecidableEq F] [Fintype I] in
theorem joint_eq_iff (v:I→V) (f:I→F) (a:V→T→A) (d:F→T→A) (i j:I) :
    joint v f a d i=joint v f a d j ↔ (a (v i),d (f i))=(a (v j),d (f j)) := by
  constructor
  · intro h
    exact Prod.ext (funext (fun t => congrArg Prod.fst (congrFun h t))) (funext (fun t => congrArg Prod.snd (congrFun h t)))
  · intro h
    exact funext (fun t => Prod.ext (congrFun (congrArg Prod.fst h) t) (congrFun (congrArg Prod.snd h) t))

omit [Fintype I] in
theorem joint_collision (v:I→V) (f:I→F) (i j:I) (differentV:v j≠v i) (differentF:f j≠f i) :
    mean (fun p:Scenarios T A V F => indicator (joint v f p.1 p.2 i=joint v f p.1 p.2 j))=
      1/(Fintype.card (Label T A):ℚ) := by
  let a : Lens (Scenarios T A V F) ((T→A)×(T→A)) := (Lens.key (v i)).prod (Lens.key (f i))
  let other (p:Scenarios T A V F) := (p.1 (v j),p.2 (f j))
  have stable (p:Scenarios T A V F) (k:(T→A)×(T→A)) : other (a.put p k)=other p := by
    simp [a,other,Lens.prod,Lens.key,Function.update_of_ne,differentV,differentF]
  have e := a.mean_collision other stable
  simp only [joint_eq_iff]
  change mean (fun p:Scenarios T A V F => indicator (a.get p=other p))=_
  rw [e]
  simp [Label,Fintype.card_prod,mul_pow]

theorem group_collision (t:T) (i j:V) (different:j≠i) :
    mean (fun p:Scenarios T A V F => indicator (p.1 i t=p.1 j t))=1/(Fintype.card A:ℚ) := by
  let lens : Lens (Scenarios T A V F) A := ((Lens.first.comp (Lens.key i)).comp (Lens.key t))
  let other (p:Scenarios T A V F) := p.1 j t
  have stable (p:Scenarios T A V F) (k:A) : other (lens.put p k)=other p := by
    simp [lens,other,Lens.comp,Lens.first,Lens.key,Function.update_of_ne,different]
  exact lens.mean_collision other stable

variable {Ω B J:Type} [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B] [DecidableEq B] [Fintype J]

theorem energy_bound (s:Ω→J→B) (slack:ℚ)
    (row:∀i, (∑j,mean (fun p => indicator (s p i=s p j)))≤
      (Fintype.card J:ℚ)/Fintype.card B+slack) :
    mean (fun p => energy (s p))≤(Fintype.card J:ℚ)*slack := by
  simp only [energy_formula,mean_sub,mean_const,mean_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  apply sub_le_iff_le_add.mpr
  calc
    _ ≤ _ := h
    _ = _ := by ring

theorem mean_indicator_le_one (p:Ω→Prop) [DecidablePred p] : mean (fun z => indicator (p z))≤1 := by
  rw [← mean_const (Ω := Ω) 1]
  exact mean_mono (fun z => indicator_bound _)

private theorem indicator_nonneg (p:Prop) [Decidable p] : 0 ≤ indicator p := by
  unfold indicator
  split <;> norm_num

theorem incidence_energy (v:I→V) (f:I→F) (bv bf:ℕ)
    (hv:∀x,Fintype.card {j:I // v j=x}≤bv) (hf:∀x,Fintype.card {j:I // f j=x}≤bf) :
    mean (fun p:Scenarios T A V F => energy (joint v f p.1 p.2))≤(Fintype.card I:ℚ)*(bv+bf:ℕ) := by
  let D : ℚ := Fintype.card (Label T A)
  have one (i j:I) : mean (fun p:Scenarios T A V F => indicator (joint v f p.1 p.2 i=joint v f p.1 p.2 j))≤
      1/D+indicator (v j=v i)+indicator (f j=f i) := by
    have pos : 0≤1/D := div_nonneg zero_le_one (Nat.cast_nonneg _)
    have upper := mean_indicator_le_one (p := fun p:Scenarios T A V F => joint v f p.1 p.2 i=joint v f p.1 p.2 j)
    by_cases ev:v j=v i
    · have hf' := indicator_nonneg (f j=f i)
      simp only [indicator,if_pos ev] at *
      linarith
    · by_cases ef:f j=f i
      · apply upper.trans
        simp only [indicator,if_neg ev,if_pos ef,add_zero]
        linarith
      · rw [joint_collision v f i j ev ef]
        simp only [indicator,if_neg ev,if_neg ef,add_zero]
        exact le_rfl
  apply energy_bound
  intro i
  calc
    _ ≤ ∑j, (1/D+indicator (v j=v i)+indicator (f j=f i)) := Finset.sum_le_sum (fun j _ => one i j)
    _ = (Fintype.card I:ℚ)/D+mass v (v i)+mass f (f i) := by
      simp [mass,Finset.sum_add_distrib,div_eq_mul_inv]
    _ ≤ _ := by
      rw [mass_card,mass_card]
      have conV : (Fintype.card {j:I // v j=v i}:ℚ)≤bv := by exact_mod_cast hv (v i)
      have conF : (Fintype.card {j:I // f j=f i}:ℚ)≤bf := by exact_mod_cast hf (f i)
      change _ ≤ (Fintype.card I:ℚ)/D+((bv+bf:ℕ):ℚ)
      push_cast
      linarith

theorem site_energy (t:T) :
    mean (fun p:Scenarios T A V F => energy (fun v => p.1 v t))≤Fintype.card V := by
  have one (i j:V) : mean (fun p:Scenarios T A V F => indicator (p.1 i t=p.1 j t))≤
      1/(Fintype.card A:ℚ)+indicator (j=i) := by
    by_cases e:j=i
    · rw [e]
      simp only [indicator,if_true,mean_const]
      linarith [div_nonneg (a := (1:ℚ)) zero_le_one (Nat.cast_nonneg (Fintype.card A))]
    · rw [group_collision (A := A) (F := F) t i j e]
      simp [indicator,e]
  have bound := energy_bound (s := fun (p:Scenarios T A V F) v => p.1 v t) 1 (fun i => by
    calc
      _ ≤ ∑j,(1/(Fintype.card A:ℚ)+indicator (j=i)) := Finset.sum_le_sum (fun j _ => one i j)
      _ = _ := by simp [Finset.sum_add_distrib,indicator,div_eq_mul_inv])
  simpa using bound

theorem all_sites_energy :
    mean (fun p:Scenarios T A V F => ∑t,energy (fun v => p.1 v t))≤(Fintype.card T:ℚ)*Fintype.card V := by
  rw [mean_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => site_energy (T := T) (A := A) (V := V) (F := F) t)

end Paper7.MainLayout

#print axioms Paper7.MainLayout.incidence_energy
#print axioms Paper7.MainLayout.all_sites_energy
