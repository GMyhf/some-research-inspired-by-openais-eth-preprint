import Paper7.GlobalTaylorSlotMask
import Mathlib.Data.Fintype.EquivFin

/-! Once the total degree is at most the number of slots, any monomial
that contains every slot consists of one chosen variable per slot. This
turns equality of the slot tensors into equality of the projected and
target polynomials. -/
noncomputable section
namespace Paper7.GlobalTaylor.Extraction
open GlobalSlot MvPolynomial Finset
open scoped Classical BigOperators
variable {I J A:Type} [Fintype J]

theorem selection (b:I→J) (m:I→₀ℕ) (full:complete b m) (small:m.degree≤Fintype.card J):
    ∃s:J↪I,(∀j,b (s j)=j) ∧ m=(ones J).embDomain s:=by
  let pick (j:J):m.support:=⟨(full j).choose,(full j).choose_spec.1⟩
  have recovers (j:J):b (pick j).val=j:=(full j).choose_spec.2
  have inj:Function.Injective pick:=by intro j k eq_;simpa only [recovers] using congrArg (fun i:m.support=>b i.val) eq_
  have many:Fintype.card J≤m.support.card:=by simpa using Fintype.card_le_of_injective pick inj
  have pos (i:I) (hi:i∈m.support):1≤m i:=Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have less:m.support.card≤m.degree:=by simpa only [sum_const,smul_eq_mul,mul_one,Finsupp.degree] using sum_le_sum (s:=m.support) pos
  have counts:Fintype.card J=Fintype.card m.support:=by rw [Fintype.card_coe];omega
  have onto:Function.Surjective pick:=((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,counts⟩).2
  have units (i:I) (hi:i∈m.support):m i=1:=by
    by_contra neq
    have hv:1<m i:=by have := pos i hi;omega
    have bad:=Finset.sum_lt_sum pos (⟨i,hi,hv⟩:∃j∈m.support,1<m j)
    change (∑_∈m.support,1)<m.degree at bad;simp only [sum_const,smul_eq_mul,mul_one] at bad;omega
  let s:J↪I:=⟨fun j=>(pick j).val,Subtype.val_injective.comp inj⟩
  refine ⟨s,recovers,?_⟩;ext i;by_cases present:i∈m.support
  · obtain ⟨j,hj⟩:=onto ⟨i,present⟩
    have eq_:s j=i:=congrArg Subtype.val hj;rw [←eq_,Finsupp.embDomain_apply,ones_val]
    exact units _ (eq_.symm ▸ present)
  · have outside:i∉Set.range s:=by rintro ⟨j,rfl⟩;exact present (pick j).property
    rw [Finsupp.embDomain_notin_range _ _ _ outside,Finsupp.notMem_support_iff.mp present]

theorem term_complete (b:I→J) (s:J↪I) (own:∀j,b (s j)=j):complete b ((ones J).embDomain s):=by
  intro j;exact ⟨s j,Finsupp.mem_support_iff.mpr (by rw [Finsupp.embDomain_apply,ones_val];decide),own j⟩

theorem project_target (b:I→J) (keys:Finset A) (sel:A→J↪I) (val:A→ℚ) (own:∀a∈keys,∀j,b (sel a j)=j)
    (P:MvPolynomial I ℚ) (deg:∀m∈P.support,m.degree≤Fintype.card J)
    (same:∀s:J↪I,(∀j,b (s j)=j)→SlotCoeff s P=SlotCoeff s (target keys sel val)):
    project b P=target keys sel val:=by
  ext m;rw [project_coeff];by_cases full:complete b m
  · rw [if_pos full];by_cases low:m.degree≤Fintype.card J
    · obtain ⟨s,recovers,eq_⟩:=selection b m full low;rw [eq_];exact same s recovers
    · have z:coeff m P=0:=notMem_support_iff.mp (fun h=>low (deg _ h));rw [z,target,coeff_sum]
      symm;apply sum_eq_zero;intro a _;rw [coeff_monomial,if_neg];intro eq_;apply low
      rw [←eq_,embedded_degree,degree_ones]
  · rw [if_neg full,target,coeff_sum];symm;apply sum_eq_zero;intro a ha;rw [coeff_monomial,if_neg]
    intro eq_;apply full;rw [←eq_];exact term_complete b (sel a) (own a ha)

theorem hidden_term:
    let P:MvPolynomial (Bool⊕Unit) ℚ:=MvPolynomial.X (Sum.inl false)*MvPolynomial.X (.inl true)
    P≠0 ∧ ∀(s:Bool↪(Bool⊕Unit)) (h:Bool→ℕ) (u:Bool→Bool),
      eval (sparse s (Sum.elim (fun _=>false) (fun _=>true)) h u) P=0:=by
  dsimp only;refine ⟨mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _),?_⟩
  intro s h u;rw [map_mul,eval_X,eval_X]
  by_cases fst:s false=Sum.inl false
  · have no:s false≠Sum.inl true:=by rw [fst];decide
    simp [sparse,no]
  · simp [sparse,fst]

end Paper7.GlobalTaylor.Extraction
#print axioms Paper7.GlobalTaylor.Extraction.project_target
#print axioms Paper7.GlobalTaylor.Extraction.hidden_term
