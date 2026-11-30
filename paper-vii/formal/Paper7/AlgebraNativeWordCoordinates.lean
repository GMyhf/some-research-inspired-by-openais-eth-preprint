import Paper7.AlgebraWordReduction
import Paper7.FinitePrecisionPromiseBase

/-! Finite coordinates of the actual two-power quotient of a finite
free odd order. Multiplication uses its public structure constants;
projection only discards digits, and division shifts those same words.
The arbitrary representatives in proofs never enter these word maps. -/

namespace Paper7.NativeFinite

open TruncatedProbeMenu NativeWords Finset
open scoped BigOperators

variable {A J : Type} [CommRing A] [Algebra Base A] [Fintype J]
  (b : Module.Basis J Base A)

noncomputable def coord (p : ℕ) (x : NativeWords.Word A p) (j : J) : FinitePrecision.Word p :=
  TruncatedProbeMenu.reduce p (b.repr (sectionOf p x) j)

theorem coord_reduce (p : ℕ) (x : A) (j : J) :
    coord b p (NativeWords.reduce A p x) j=TruncatedProbeMenu.reduce p (b.repr x j) :=
  (NativeWords.coordinates b _ _ p).mp (section_spec p _) j

theorem coord_injective (p : ℕ) : Function.Injective (coord b p) := by
  intro x y eqn
  have h := (NativeWords.coordinates b (sectionOf p x) (sectionOf p y) p).mpr (congrFun eqn)
  simpa only [section_spec] using h

noncomputable def pack (p : ℕ) (x : J→FinitePrecision.Word p) : NativeWords.Word A p :=
  NativeWords.reduce A p (∑j,((x j).val : Base) • b j)

theorem coord_pack (p : ℕ) (x : J→FinitePrecision.Word p) (j : J) : coord b p (pack b p x) j=x j := by
  classical
  rw [pack,coord_reduce]
  simp only [map_sum,map_smul,Module.Basis.repr_self,Finsupp.finset_sum_apply,
    Finsupp.smul_apply,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true,map_natCast,ZMod.natCast_zmod_val]

theorem pack_coord (p : ℕ) (x : NativeWords.Word A p) : pack b p (coord b p x)=x := by
  apply coord_injective b p
  funext j
  exact coord_pack b p _ j

noncomputable def down {h w : ℕ} (hw : h ≤ w) : NativeWords.Word A w→+*NativeWords.Word A h :=
  Ideal.Quotient.lift _ (NativeWords.reduce A h) (by
    intro x hx
    apply (NativeWords.zero_iff A h x).mpr
    exact (pow_dvd_pow (2 : A) hw).trans (Ideal.mem_span_singleton.mp hx))

omit [Algebra Base A] in
theorem down_reduce {h w : ℕ} (hw : h ≤ w) (x : A) :
    down (A:=A) hw (NativeWords.reduce A w x)=NativeWords.reduce A h x := rfl

theorem down_coord {h w : ℕ} (hw : h ≤ w) (x : NativeWords.Word A w) (j : J) :
    coord b h (down hw x) j=FinitePrecision.narrow hw (coord b w x j) := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [down_reduce,coord_reduce,coord_reduce,PromisePrecision.reduce_narrow]

theorem coord_add (p : ℕ) (x y : NativeWords.Word A p) (j : J) :
    coord b p (x+y) j=coord b p x j+coord b p y j := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [←map_add,coord_reduce,coord_reduce,coord_reduce]
  simp only [map_add,Finsupp.add_apply]

theorem coord_sub (p : ℕ) (x y : NativeWords.Word A p) (j : J) :
    coord b p (x-y) j=coord b p x j-coord b p y j := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [←map_sub,coord_reduce,coord_reduce,coord_reduce]
  simp only [map_sub,Finsupp.sub_apply]

theorem basis_product (x y : A) (j : J) :
    b.repr (x*y) j=∑k,∑i,(b.repr x k*b.repr y i)*b.repr (b k*b i) j := by
  calc
    _=b.repr ((∑k,b.repr x k • b k)*(∑i,b.repr y i • b i)) j := by rw [b.sum_repr,b.sum_repr]
    _=_ := by
      simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
        Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro k _
      ring

theorem coord_mul (p : ℕ) (x y : NativeWords.Word A p) (j : J) :
    coord b p (x*y) j=∑k,∑i,(coord b p x k*coord b p y i)*
      TruncatedProbeMenu.reduce p (b.repr (b k*b i) j) := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [←map_mul,coord_reduce,basis_product]
  simp only [map_sum,map_mul,coord_reduce]

noncomputable def divide (p a : ℕ) (x : NativeWords.Word A (a+p)) : NativeWords.Word A p :=
  pack b p (fun j=>FinitePrecision.publicShift p a (coord b (a+p) x j))

def Legal (p a : ℕ) (x : NativeWords.Word A (a+p)) : Prop :=
  ∀j,2^a∣(coord b (a+p) x j).val

theorem coord_scaled (p a : ℕ) (x : A) (j : J) :
    coord b (a+p) (NativeWords.reduce A (a+p) ((2 : A)^a*x)) j=
      TruncatedProbeMenu.reduce (a+p) ((2 : Base)^a*b.repr x j) := by
  rw [coord_reduce]
  have e : (2 : A)^a*x=(2 : Base)^a • x := by simp only [Algebra.smul_def,map_pow,map_ofNat]
  rw [e,map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem divide_scaled (p a : ℕ) (x : A) :
    Legal b p a (NativeWords.reduce A (a+p) ((2 : A)^a*x)) ∧
    divide b p a (NativeWords.reduce A (a+p) ((2 : A)^a*x))=NativeWords.reduce A p x := by
  constructor
  · intro j
    rw [coord_scaled]
    exact (PromisePrecision.scaled_word p a _).1
  · apply coord_injective b p
    funext j
    rw [divide,coord_pack,coord_scaled,coord_reduce]
    exact (PromisePrecision.scaled_word p a _).2

#print axioms coord_mul
#print axioms down_coord
#print axioms divide_scaled

end Paper7.NativeFinite
