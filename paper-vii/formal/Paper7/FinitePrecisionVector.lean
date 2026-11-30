import Paper7.FinitePrecisionWord
import Mathlib.LinearAlgebra.Basis.Defs

/-! Finite-free word algebras, with actual extension multiplication,
unit inversion, compatible projections and independent coordinate
reassembly. The scalar inputs are the original integer representatives. -/

namespace Paper7.FinitePrecision

open scoped BigOperators

variable {ι J : Type} [Fintype J] {side : ι→ℕ}

private theorem word_constant (w : ℕ) (r : Word w) :
    WordGate side w (fun _=>r) := by
  simpa using WordGate.constant (side:=side) w (r.val : ℤ)

private theorem word_sum {w : ℕ} (f : J→Box side→Word w) (hf : ∀i,WordGate side w (f i)) :
    WordGate side w (fun x=>∑i,f i x) := by
  classical
  have hh (s : Finset J) : WordGate side w (fun x=>∑i∈s,f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using word_constant (side:=side) w 0
    | insert i s hi ih => simpa [Finset.sum_insert hi] using WordGate.add (hf i) ih
  exact hh Finset.univ

variable {S : ℕ→Type} [∀w,CommRing (S w)] [∀w,Algebra (Word w) (S w)]
variable (b : ∀w,Module.Basis J (Word w) (S w))

noncomputable def assemble (w : ℕ) (g : J→Word w) : S w := (b w).equivFun.symm g

theorem assemble_coord (w : ℕ) (g : J→Word w) (j : J) : (b w).repr (assemble b w g) j=g j := by
  simpa only [Module.Basis.equivFun_apply] using congrFun ((b w).equivFun.apply_symm_apply g) j

private theorem basis_product (w : ℕ) (x y : S w) (j : J) :
    (b w).repr (x*y) j=∑k,∑i,((b w).repr x k*(b w).repr y i)*(b w).repr (b w k*b w i) j := by
  let e := b w
  calc
    _=e.repr ((∑k,e.repr x k • e k)*(∑i,e.repr y i • e i)) j := by rw [e.sum_repr,e.sum_repr]
    _=_ := by
      simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply,smul_eq_mul,e]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring

def Coordinates {w : ℕ} (f : Box side→S w) : Prop :=
  ∀j,WordGate side w (fun x=>(b w).repr (f x) j)

omit [Fintype J] in
private theorem coords_const {w : ℕ} (r : S w) : Coordinates (side:=side) b (fun _=>r) :=
  fun j=>word_constant w ((b w).repr r j)

private theorem coords_mul {w : ℕ} {f g : Box side→S w} (hf : Coordinates b f) (hg : Coordinates b g) :
    Coordinates b (fun x=>f x*g x) := by
  intro j
  rw [show (fun x=>(b w).repr (f x*g x) j)=(fun x=>∑k,∑i,((b w).repr (f x) k*(b w).repr (g x) i)*(b w).repr (b w k*b w i) j) from funext (fun x=>basis_product b w (f x) (g x) j)]
  exact word_sum _ (fun k=>word_sum _ (fun i=>WordGate.mul (WordGate.mul (hf k) (hg i))
    (word_constant w ((b w).repr (b w k*b w i) j))))

private theorem coords_pow {w : ℕ} {f : Box side→S w} (hf : Coordinates b f) (n : ℕ) :
    Coordinates b (fun x=>f x^n) := by
  induction n with
  | zero => simpa using coords_const (side:=side) b (1:S w)
  | succ n ih => simpa only [pow_succ] using coords_mul b ih hf

inductive AlgebraGate (side : ι→ℕ) : (w : ℕ)→(Box side→S w)→Prop where
  | input (w : ℕ) (i : ι) : AlgebraGate side w (fun x=>(x i).val)
  | constant (w : ℕ) (r : S w) : AlgebraGate side w (fun _=>r)
  | add {w f g} : AlgebraGate side w f→AlgebraGate side w g→AlgebraGate side w (fun x=>f x+g x)
  | sub {w f g} : AlgebraGate side w f→AlgebraGate side w g→AlgebraGate side w (fun x=>f x-g x)
  | mul {w f g} : AlgebraGate side w f→AlgebraGate side w g→AlgebraGate side w (fun x=>f x*g x)
  | reciprocal {w f g} : AlgebraGate side w f→(∀x,f x*g x=1)→AlgebraGate side w g
  | project {w v f} (h : v≤w) (π : S w→+*S v)
      (hp : ∀z j,(b v).repr (π z) j=narrow h ((b w).repr z j)) :
      AlgebraGate side w f→AlgebraGate side v (fun x=>π (f x))
  | reassemble {w} (g : J→Box side→Word w) (hg : ∀j,WordGate side w (g j)) :
      AlgebraGate side w (fun x=>assemble b w (fun j=>g j x))

theorem algebraGate_coordinates {w : ℕ} {f : Box side→S w} (hf : AlgebraGate b side w f) :
    Coordinates b f := by
  classical
  induction hf with
  | input w i =>
    intro j
    have he (x : Box side) : ((x i).val : S w)=((x i).val : Word w) • (1:S w) := by simp [Algebra.smul_def]
    simp only [he,map_smul,Finsupp.smul_apply,smul_eq_mul]
    exact WordGate.mul (WordGate.input _ _) (word_constant _ _)
  | constant w r => exact coords_const b r
  | add _ _ hf hg => intro j;simpa using WordGate.add (hf j) (hg j)
  | sub _ _ hf hg => intro j;simpa using WordGate.sub (hf j) (hg j)
  | mul _ _ hf hg => exact coords_mul b hf hg
  | @reciprocal w f g _ hinv h =>
    letI : Fintype (S w) := Fintype.ofEquiv (J→Word w) (b w).equivFun.symm.toEquiv
    have he : (fun x=>f x^(Fintype.card (S w)ˣ-1))=g := funext (fun x=>unit_reciprocal_power _ _ (hinv x))
    exact he ▸ coords_pow b h _
  | project h π hp _ hf =>
    intro j;simp only [hp]
    exact WordGate.project h (hf j)
  | reassemble g hg => intro j;simpa only [assemble_coord] using hg j

noncomputable def algebraShift (p a : ℕ) (z : S (a+p)) : S p :=
  assemble b p (fun j=>publicShift p a ((b (a+p)).repr z j))

def AlgebraTerminal (p a : ℕ) (f : Box side→S p) : Prop :=
  ∃g : Box side→S (a+p), AlgebraGate b side (a+p) g ∧
    ∀x,(∀j,2^a∣((b (a+p)).repr (g x) j).val) ∧ algebraShift b p a (g x)=f x

noncomputable def coordLift (p : ℕ) (f : Box side→S p) (j : J) (x : Box side) : ℤ := ((b p).repr (f x) j).val

theorem algebraTerminal_iff (p a : ℕ) (f : Box side→S p) :
    AlgebraTerminal b p a f ↔ ∀j,WordTerminal p a (coordLift b p f j) := by
  constructor
  · rintro ⟨g,hg,hh⟩ j
    refine ⟨fun x=>(b (a+p)).repr (g x) j,algebraGate_coordinates b hg j,fun x=>⟨(hh x).1 j,?_⟩⟩
    have he := congrArg (fun z=>(b p).repr z j) (hh x).2
    simpa [algebraShift,assemble_coord,coordLift] using he
  · intro hh
    choose g hg hq using hh
    let G (x : Box side) := assemble b (a+p) (fun j=>g j x)
    refine ⟨G,.reassemble g hg,fun x=>⟨fun j=>?_,?_⟩⟩
    · simpa only [G,assemble_coord] using (hq j x).1
    · apply (b p).equivFun.injective
      funext j
      simpa [G,Module.Basis.equivFun_apply,algebraShift,assemble_coord,coordLift] using (hq j x).2

variable [Fintype ι] [DecidableEq ι]

theorem least_algebra_terminal (p : ℕ) (f : Box side→S p) :
    IsLeast {a|AlgebraTerminal b p a f} (Finset.univ.sup (fun j=>terminalPrice p (coordLift b p f j))) := by
  have he (a:ℕ) : AlgebraTerminal b p a f ↔ Finset.univ.sup (fun j=>terminalPrice p (coordLift b p f j))≤a := by
    simp only [algebraTerminal_iff,wordTerminal_iff_terminal,terminal_iff_price_le,Finset.sup_le_iff,Finset.mem_univ,true_implies]
  exact ⟨(he _).mpr le_rfl,fun a ha=>(he a).mp ha⟩

#print axioms algebraGate_coordinates
#print axioms algebraTerminal_iff
#print axioms least_algebra_terminal

end Paper7.FinitePrecision
