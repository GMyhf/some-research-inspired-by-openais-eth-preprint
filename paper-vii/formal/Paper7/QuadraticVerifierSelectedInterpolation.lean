import Paper7.QuadraticVerifierCount
import Mathlib.Algebra.CharP.Two

/-! Recover a true quadratic function from exactly its weight-zero,
weight-one and weight-two values; these samples do not certify an
unrestricted function's degree. -/

namespace Paper7.QuadraticVerifier.SelectedInterpolation
open scoped BigOperators

def unit (i : Fin n) : X n := Pi.single i 1

theorem dot_unit (l : X n) (i : Fin n) : dot l (unit i)=l i := by
  simp [dot,unit,Pi.single_apply]

theorem dot_add_input (l x y : X n) : dot l (x+y)=dot l x+dot l y := by
  simp [dot,mul_add,Finset.sum_add_distrib]

theorem bil_unit (q : Fin n→Fin n→F) (i : Fin n) : bil q (unit i)=q i i := by
  simp [bil,dot_unit]

theorem bil_pair (q : Fin n→Fin n→F) (i j : Fin n) :
    bil q (unit i+unit j)=q i i+q i j+q j i+q j j := by
  simp only [bil,dot_add_input,dot_unit]
  ring

theorem at_zero (p : Poly n) : p.eval 0=p.c := by simp [Poly.eval,dot,bil]

theorem at_unit (p : Poly n) (i : Fin n) : p.eval (unit i)=p.c+p.l i+p.q i i := by
  simp only [Poly.eval,dot_unit,bil_unit]

theorem at_pair (p : Poly n) (i j : Fin n) :
    p.eval (unit i+unit j)=p.c+p.l i+p.l j+p.q i i+p.q i j+p.q j i+p.q j j := by
  simp only [Poly.eval,dot_add_input,dot_unit,bil_pair]
  ring

theorem bil_upper (q : Fin n→Fin n→F) (x : X n) :
    bil q x=dot (fun i=>q i i) x+
      bil (fun i j=>if i<j then q i j+q j i else 0) x := by
  have split (i j : Fin n) : q i j*x j*x i=
      (if j=i then q i i*x i else 0)+
      (if i<j then q i j*x j*x i else 0)+
      (if j < i then q i j*x j*x i else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,(ne_of_lt h).symm,not_lt.mpr h.le]
    · simp only [lt_self_iff_false,if_false,if_true,add_zero]
      rw [mul_assoc,field_square]
    · simp [h,ne_of_lt h,not_lt.mpr h.le]
  have lower : (∑i : Fin n,∑j : Fin n,if j < i then q i j*x j*x i else 0)=
      ∑i : Fin n,∑j : Fin n,if i<j then q j i*x j*x i else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _;apply Finset.sum_congr rfl;intro j _
    by_cases h:i<j
    · simp only [if_pos h];ring
    · simp only [if_neg h]
  calc
    bil q x=∑i : Fin n,∑j : Fin n,q i j*x j*x i := by
      simp only [bil,dot,Finset.sum_mul]
    _ = (∑i : Fin n,q i i*x i)+
        (∑i : Fin n,∑j : Fin n,if i<j then q i j*x j*x i else 0)+
        (∑i : Fin n,∑j : Fin n,if j < i then q i j*x j*x i else 0) := by
      calc
        _ = ∑i : Fin n,∑j : Fin n,
            ((if j=i then q i i*x i else 0)+(if i<j then q i j*x j*x i else 0)+
              (if j < i then q i j*x j*x i else 0)) := by
          apply Finset.sum_congr rfl;intro i _
          apply Finset.sum_congr rfl;intro j _;exact split i j
        _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    _ = _ := by
      rw [lower,add_assoc,←Finset.sum_add_distrib]
      congr 1
      unfold bil dot
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h:i<j
      · simp only [if_pos h,add_mul]
      · simp only [if_neg h,zero_mul,add_zero]

def normalize (p : Poly n) : Poly n := poly p.c (fun i=>p.l i+p.q i i)
  (fun i j=>if i<j then p.q i j+p.q j i else 0)

theorem normalize_eval (p : Poly n) (x : X n) : (normalize p).eval x=p.eval x := by
  simp only [normalize,Poly.eval,poly_c,poly_l,poly_q,dot_add]
  rw [bil_upper p.q x]
  ring

/-- All oracle calls are cached before the coefficient arithmetic. -/
def sample (f : X n→F) : Poly n :=
  let c:=f 0
  let singles:=Vector.ofFn (fun i=>f (unit i))
  let pairs:=Vector.ofFn (fun i : Fin n=>Vector.ofFn (fun j : Fin n=>
    if i<j then f (unit i+unit j) else 0))
  poly c (fun i=>singles[i.val]-c) (fun i j=>
    if i<j then pairs[i.val][j.val]-singles[i.val]-singles[j.val]+c else 0)

theorem sample_quadratic (p : Poly n) : sample p.eval=normalize p := by
  have lin (i : Fin n) : p.eval (unit i)-p.eval 0=p.l i+p.q i i := by
    rw [at_unit,at_zero];ring
  have quad (i j : Fin n) : p.eval (unit i+unit j)-p.eval (unit i)-p.eval (unit j)+p.eval 0=
      p.q i j+p.q j i := by rw [at_pair,at_unit,at_unit,at_zero];ring
  simp only [sample,Vector.getElem_ofFn,at_zero,normalize]
  congr 1
  · funext i;simpa only [at_zero] using lin i
  · funext i j
    by_cases h:i<j
    · simp only [h,if_true]
      simpa only [at_zero] using quad i j
    · simp only [h,if_false]

/-- The witness is used only to establish the degree promise. The
returned array is built from the original function's actual samples. -/
theorem reconstruct (f : X n→F) (quadratic : ∃ p : Poly n,∀ x,f x=p.eval x) :
    ∀ x,(sample f).eval x=f x := by
  obtain ⟨p,hp⟩:=quadratic
  have he:f=p.eval:=funext hp
  rw [he,sample_quadratic]
  exact normalize_eval p

def support (x : X n) : Finset (Fin n) := Finset.univ.filter fun i=>x i≠0

theorem unit_weight (i : Fin n) : (support (unit i)).card≤1 := by
  have eq : support (unit i)={i} := by ext j;simp [support,unit,Pi.single_apply]
  rw [eq,Finset.card_singleton]

theorem pair_weight (i j : Fin n) : (support (unit i+unit j)).card≤2 := by
  have sub : support (unit i+unit j)⊆{i,j} := by
    intro k hk
    by_contra hn
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    have hz : (unit i+unit j) k=0 := by simp [unit,hn.1,hn.2]
    exact (Finset.mem_filter.mp hk).2 hz
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _ |>.trans (by simp))

#print axioms normalize_eval
#print axioms sample_quadratic
#print axioms reconstruct
#print axioms pair_weight
end Paper7.QuadraticVerifier.SelectedInterpolation
