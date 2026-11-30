import Paper7.AlgebraNativeWordCoordinates
import Paper7.AlgebraNativeArithmeticSyntax

/-! Typed programs for finite-free native word algebras, compiled to
their actual base-coordinate words. The permitted instructions have
no private representative extension, digit test or private branch. -/

namespace Paper7.NativePrograms

open TruncatedProbeMenu NativeFinite Finset
open scoped BigOperators

variable {A J X I : Type} [CommRing A] [Algebra Base A] [Fintype J]
  (b : Module.Basis J Base A) (raw : I→X→ℤ)

def Coordinates (caps : List ℕ) (w : ℕ) (f : X→NativeWords.Word A w) : Prop :=
  ∀j,PrivateProgram raw caps w (fun x=>coord b w (f x) j)

private theorem word_constant (caps : List ℕ) (w : ℕ) (v : FinitePrecision.Word w) :
    PrivateProgram raw caps w (fun _=>v) := by
  convert PrivateProgram.constant (raw:=raw) caps w (v.val : ℤ) using 1
  funext x
  simp

omit [Fintype J] in
theorem constant (caps : List ℕ) (w : ℕ) (v : NativeWords.Word A w) :
    Coordinates b raw caps w (fun _=>v) := fun j=>word_constant raw caps w (coord b w v j)

theorem input (w : ℕ) (i : I) :
    Coordinates b raw [] w (fun x=>NativeWords.reduce A w (raw i x : A)) := by
  intro j
  have eqn (z : ℤ) : (z : A)=(z : Base) • (1 : A) := by simp [Algebra.smul_def]
  simp only [coord_reduce,eqn,map_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,map_intCast]
  exact (PrivateProgram.input w i).mul (word_constant raw [] w (TruncatedProbeMenu.reduce w (b.repr 1 j)))

theorem add {caps w f g} (hf : Coordinates b raw caps w f) (hg : Coordinates b raw caps w g) :
    Coordinates b raw caps w (fun x=>f x+g x) := by
  intro j
  simp only [coord_add]
  exact (hf j).add (hg j)

theorem sub {caps w f g} (hf : Coordinates b raw caps w f) (hg : Coordinates b raw caps w g) :
    Coordinates b raw caps w (fun x=>f x-g x) := by
  intro j
  simp only [coord_sub]
  exact (hf j).sub (hg j)

private theorem word_sum {K : Type} (s : Finset K) {caps w} (f : K→X→FinitePrecision.Word w)
    (h : ∀k∈s,PrivateProgram raw caps w (f k)) : PrivateProgram raw caps w (fun x=>∑k∈s,f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using word_constant raw caps w 0
  | insert i s no ih =>
    simpa only [sum_insert no] using (h i (mem_insert_self ..)).add
      (ih (fun j hj=>h j (mem_insert_of_mem hj)))

theorem mul {caps w f g} (hf : Coordinates b raw caps w f) (hg : Coordinates b raw caps w g) :
    Coordinates b raw caps w (fun x=>f x*g x) := by
  intro j
  simp only [coord_mul]
  apply word_sum
  intro k _
  apply word_sum
  intro i _
  exact ((hf k).mul (hg i)).mul (word_constant raw caps w (TruncatedProbeMenu.reduce w (b.repr (b k*b i) j)))

theorem sum {K : Type} (s : Finset K) {caps w} (f : K→X→NativeWords.Word A w)
    (h : ∀k∈s,Coordinates b raw caps w (f k)) :
    Coordinates b raw caps w (fun x=>∑k∈s,f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant b raw caps w 0
  | insert i s no ih =>
    simpa only [sum_insert no] using add b raw (h i (mem_insert_self ..))
      (ih (fun j hj=>h j (mem_insert_of_mem hj)))

theorem prod {K : Type} (s : Finset K) {caps w} (f : K→X→NativeWords.Word A w)
    (h : ∀k∈s,Coordinates b raw caps w (f k)) :
    Coordinates b raw caps w (fun x=>∏k∈s,f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant b raw caps w 1
  | insert i s no ih =>
    simpa only [prod_insert no] using mul b raw (h i (mem_insert_self ..))
      (ih (fun j hj=>h j (mem_insert_of_mem hj)))

theorem project {caps w v f} (hw : v ≤ w) (hf : Coordinates b raw caps w f) :
    Coordinates b raw caps v (fun x=>down hw (f x)) := by
  intro j
  simp only [down_coord]
  exact (hf j).project hw

theorem quotient {caps w a c f} (ac : a ≤ c) (hf : Coordinates b raw caps (a+w) f)
    (legal : ∀x,Legal b w a (f x)) :
    Coordinates b raw (c::caps) w (fun x=>divide b w a (f x)) := by
  intro j
  simp only [divide,coord_pack]
  exact PrivateProgram.quotient ac (hf j) (fun x=>legal x j)

omit [Fintype J] in
theorem keep {caps w f} (c : ℕ) (hf : Coordinates b raw caps w f) :
    Coordinates b raw (c::caps) w f := fun j=>(hf j).keep c

#print axioms input
#print axioms mul
#print axioms quotient

end Paper7.NativePrograms
