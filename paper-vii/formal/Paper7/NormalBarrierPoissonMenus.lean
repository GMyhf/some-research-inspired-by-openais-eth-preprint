import Paper7.NormalBarrierPoissonSampleEvents

/-! A single fixed-size ordered sample works for every preselected
coordinate relabeling. The original support list is selected only after
the union bound; its size is at most the fixed sample count. -/

noncomputable section
namespace Paper7.NormalBarrier.WitnessPoisson

open Finset
open scoped BigOperators Classical

variable {X Y J S T : Type} [Fintype X] [Fintype Y] [Fintype J] [Fintype S] [Fintype T]

def sampleProbability (n : ℕ) (P : (Fin n→X)→Prop) : ℝ :=
  Records.mass (fun _ : Fin n→X=>((Fintype.card X:ℝ)^n)⁻¹) P

theorem sample_probability_count (n : ℕ) (P : (Fin n→X)→Prop) :
    sampleProbability n P=((univ.filter P).card:ℝ)/(Fintype.card X:ℝ)^n := by
  unfold sampleProbability Records.mass
  have e : (∑x : Fin n→X,((Fintype.card X:ℝ)^n)⁻¹*Records.ind (P x))=
      ∑_x∈univ.filter P,((Fintype.card X:ℝ)^n)⁻¹ := by
    rw [sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases h : P x <;> simp [Records.ind,h]
  rw [e,sum_const,nsmul_eq_mul,div_eq_mul_inv]

theorem sample_probability_all [Nonempty X] (n : ℕ) :
    sampleProbability n (fun _ : Fin n→X=>True)=1 := by
  rw [sample_probability_count]
  simp only [filter_true,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  exact div_self (by positivity)

theorem sample_probability_equiv (n : ℕ) (e : X≃Y) (P : (Fin n→Y)→Prop) :
    sampleProbability n (fun x : Fin n→X=>P (e ∘ x))=sampleProbability n P := by
  let E : (Fin n→X)≃(Fin n→Y) := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  unfold sampleProbability Records.mass
  rw [Fintype.card_congr e,←E.sum_comp]
  rfl

def failureBound (n : ℕ) : ℝ := (4*(n:ℝ)+2)*(1-1/(2*Real.exp 1))^n

theorem family_sample [Nonempty X] [Nonempty J] [Nonempty S]
    (n : ℕ) (positive : 1≤n) (buckets : Fintype.card J=n)
    (layout : T→X≃J×S) (G : T→J→Finset S)
    (half : ∀t j,Fintype.card S≤2*(G t j).card)
    (room : (Fintype.card T:ℝ)*failureBound n<1) :
    ∃x : Fin n→X,∀t,isolatedSample (G t) (layout t ∘ x) := by
  have each (t : T) :
      sampleProbability n (fun x : Fin n→X=>¬isolatedSample (G t) (layout t ∘ x))≤failureBound n := by
    rw [sample_probability_equiv n (layout t) (fun z=>¬isolatedSample (G t) z),sample_probability_count]
    convert failure_count n positive buckets (G t) (half t) using 1
    congr 3
    ext x
    simp only [mem_filter]
  have union : sampleProbability n (fun x : Fin n→X=>∃t,¬isolatedSample (G t) (layout t ∘ x))≤
      (Fintype.card T:ℝ)*failureBound n := by
    apply le_trans (Records.mass_cover (w:=fun _ : Fin n→X=>((Fintype.card X:ℝ)^n)⁻¹)
      (fun _=>by positivity) (fun _ h=>h))
    calc
      _ ≤∑_t : T,failureBound n := sum_le_sum (fun t _=>each t)
      _ =_ := by rw [sum_const,nsmul_eq_mul,card_univ]
  by_contra! all_bad
  have exact_all : sampleProbability n (fun x : Fin n→X=>∃t,¬isolatedSample (G t) (layout t ∘ x))=1 := by
    have e : (fun x : Fin n→X=>∃t,¬isolatedSample (G t) (layout t ∘ x))=(fun _=>True) := by
      funext x;exact propext ⟨fun _=>True.intro,fun _=>all_bad x⟩
    rw [e,sample_probability_all]
  rw [exact_all] at union
  exact (not_le_of_gt room) union

theorem family_list [Nonempty X] [Nonempty J] [Nonempty S]
    (n : ℕ) (positive : 1≤n) (buckets : Fintype.card J=n)
    (layout : T→X≃J×S) (G : T→J→Finset S)
    (half : ∀t j,Fintype.card S≤2*(G t j).card)
    (room : (Fintype.card T:ℝ)*failureBound n<1) :
    ∃W : Finset X,W.Nonempty ∧ W.card≤n ∧
      ∀t,∃j : J,∃s∈G t j,∀y : S,(layout t).symm (j,y)∈W ↔ y=s := by
  obtain ⟨x,hx⟩:=family_sample n positive buckets layout G half room
  let W:=univ.image x
  have ne : W.Nonempty := ⟨x ⟨0,by omega⟩,mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,rfl⟩⟩
  have size : W.card≤n := (card_image_le (s:=univ) (f:=x)).trans (by simp)
  refine ⟨W,ne,size,?_⟩
  intro t
  obtain ⟨i,good,unique⟩:=hx t
  refine ⟨(layout t (x i)).1,(layout t (x i)).2,good,fun y=>?_⟩
  constructor
  · intro present
    obtain ⟨k,_,hk⟩:=mem_image.mp present
    have ek : layout t (x k)=((layout t (x i)).1,y) := by rw [hk,Equiv.apply_symm_apply]
    have head : ((layout t ∘ x) k).1=((layout t ∘ x) i).1 := by
      simpa only [Function.comp_apply] using congrArg (fun z : J×S=>z.1) ek
    have ki:=unique k head
    subst k
    exact (congrArg Prod.snd ek).symm
  · intro same
    subst y
    have back : (layout t).symm ((layout t (x i)).1,(layout t (x i)).2)=x i :=
      (layout t).symm_apply_apply (x i)
    rw [back]
    exact mem_image.mpr ⟨i,mem_univ _,rfl⟩

#print axioms family_sample
#print axioms family_list

end Paper7.NormalBarrier.WitnessPoisson
end
