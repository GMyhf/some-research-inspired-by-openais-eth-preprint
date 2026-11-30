import Paper7.AlgebraShadowCongruence
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Actual reduction modulo the two-power ideal in arbitrary integral
coefficient algebras, canonical coordinate sections on every finite
free odd order, and the corresponding coefficientwise criterion. -/

namespace Paper7.NativeWords

open TruncatedProbeMenu FinitePrecision Finset
open scoped BigOperators

variable (A : Type) [CommRing A]

def modulus (p:ℕ) : Ideal A := Ideal.span {(2:A)^p}
abbrev Word (p:ℕ) := A ⧸ modulus A p
noncomputable abbrev reduce (p:ℕ) : A→+*Word A p := Ideal.Quotient.mk _

theorem zero_iff (p:ℕ) (x:A) : reduce A p x=0 ↔ (2:A)^p∣x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem two_zero (p:ℕ) : (2:Word A p)^p=0 := by
  simpa only [map_pow,map_ofNat] using (zero_iff A p _).mpr (dvd_refl ((2:A)^p))

theorem same_iff (p:ℕ) (x y:A) : reduce A p x=reduce A p y ↔ (2:A)^p∣x-y := by
  rw [←zero_iff,map_sub,sub_eq_zero]

variable {A} {S R:Type} [CommRing S] [CommRing R]

noncomputable def map (φ:A→+*S) (p:ℕ) : Word A p→+*Word S p :=
  Ideal.Quotient.lift _ ((reduce S p).comp φ) (by
    intro x hx
    apply (zero_iff _ _ _).mpr
    have d : (2:A)^p∣x:=Ideal.mem_span_singleton.mp hx
    simpa only [map_pow,map_ofNat] using map_dvd φ d)

theorem map_reduce (φ:A→+*S) (p:ℕ) (x:A) : map φ p (reduce A p x)=reduce S p (φ x) := rfl

theorem close_of_same (ι:A→+*R) (p:ℕ) (x y:A) (same:reduce A p x=reduce A p y) :
    NativeCongruence.Close ι p (ι x) (ι y) := by
  obtain ⟨e,he⟩:=(same_iff A p x y).mp same
  refine ⟨e,?_⟩;have h:=congrArg ι he
  rw [map_sub,map_mul,map_pow,map_ofNat] at h
  linear_combination h

noncomputable def sectionOf (p:ℕ) (q:Word A p) : A := Classical.choose (Ideal.Quotient.mk_surjective q)

theorem section_spec (p:ℕ) (q:Word A p) : reduce A p (sectionOf p q)=q :=
  Classical.choose_spec (Ideal.Quotient.mk_surjective q)

variable {I:Type} [Fintype I] [Algebra Base A]

noncomputable def least (b:Module.Basis I Base A) (p:ℕ) (q:Word A p) : A :=
  ∑i,((TruncatedProbeMenu.reduce p (b.repr (sectionOf p q) i)).val:Base) • b i

theorem least_correct (b:Module.Basis I Base A) (p:ℕ) (q:Word A p) : reduce A p (least b p q)=q := by
  apply Eq.trans _ (section_spec p q)
  conv_rhs => rw [←b.sum_repr (sectionOf p q)]
  simp only [least,map_sum,Algebra.smul_def,map_mul]
  apply sum_congr rfl;intro i _;congr 1
  let φ : Base→+*Word A p := (reduce A p).comp (algebraMap Base A)
  have eq := cast_representative (two_zero A p) φ (b.repr (sectionOf p q) i)
  simpa only [map_natCast] using eq

theorem least_coords (b:Module.Basis I Base A) (p:ℕ) (q:Word A p) (i:I) :
    b.repr (least b p q) i=((TruncatedProbeMenu.reduce p (b.repr (sectionOf p q) i)).val:Base) := by
  classical
  simp only [least,map_sum,map_smul,Module.Basis.repr_self,Finsupp.finset_sum_apply,Finsupp.smul_apply,
    Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]

theorem coordinates (b:Module.Basis I Base A) (x y:A) (p:ℕ) :
    reduce A p x=reduce A p y ↔ ∀i,TruncatedProbeMenu.reduce p (b.repr x i)=TruncatedProbeMenu.reduce p (b.repr y i) := by
  constructor
  · intro h i
    obtain ⟨e,he⟩:=(same_iff A p x y).mp h
    rw [←sub_eq_zero,←map_sub,PromisePrecision.reduce_zero_iff]
    refine ⟨b.repr e i,?_⟩
    have hs : (2:A)^p*e=((2:Base)^p) • e := by simp only [Algebra.smul_def,map_pow,map_ofNat]
    rw [hs] at he
    have eq:=congrArg (fun z=>b.repr z i) he
    simpa only [map_sub,map_smul,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul] using eq
  · intro h
    rw [←b.sum_repr x,←b.sum_repr y,map_sum,map_sum]
    apply sum_congr rfl;intro i _;simp only [Algebra.smul_def,map_mul];congr 1
    let φ : Base→+*Word A p := (reduce A p).comp (algebraMap Base A)
    exact (cast_representative (two_zero A p) φ _).symm.trans ((congrArg (fun z:FinitePrecision.Word p=>(z.val:Word A p)) (h i)).trans (cast_representative (two_zero A p) φ _))

#print axioms close_of_same
#print axioms least_correct
#print axioms least_coords
#print axioms coordinates

end Paper7.NativeWords
