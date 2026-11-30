import Paper7.FeatureCompilerMap

/-! Heterogeneous finite feature coordinates are embedded in a common
dimension by zero padding, preserving the actual affine/bilinear tables
and every intermediate register of a shared DAG. -/

namespace Paper7.FeaturePadding

open SharedCircuit FeatureProgram TreeDescent FiniteArithmetic
open scoped BigOperators

structure Axis where
  carrier : Type
  fin : Fintype carrier

attribute [instance] Axis.fin

def Axis.size (a : Axis) := Fintype.card a.carrier

noncomputable def pad {R : Type} [Zero R] (a : Axis) (D : ℕ) (f : a.carrier→R) (j : Fin D) : R :=
  if h : j.val<a.size then f ((Fintype.equivFin a.carrier).symm ⟨j,h⟩) else 0

theorem sum_pad {R : Type} [AddCommMonoid R] (a : Axis) (D : ℕ) (h : a.size≤D) (f : a.carrier→R) :
    ∑j : Fin D,pad a D f j=∑i,f i := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  have hl (i : Fin a.size) : pad a (a.size+e) f (Fin.castAdd e i)=f ((Fintype.equivFin a.carrier).symm i) := by
    simp [pad,i.isLt]
  have hr (i : Fin e) : pad a (a.size+e) f (Fin.natAdd a.size i)=0 := by simp [pad]
  simp only [hl,hr,Finset.sum_const_zero,add_zero]
  exact Equiv.sum_comp (Fintype.equivFin a.carrier).symm f

theorem pad_mul {R : Type} [MulZeroClass R] (a : Axis) (D : ℕ) (f g : a.carrier→R) (j : Fin D) :
    pad a D (fun i=>f i*g i) j=pad a D f j*pad a D g j := by unfold pad;split_ifs <;> simp

theorem pad_hit {R : Type} [Zero R] (a : Axis) (D : ℕ) (j : Fin D) (h : j.val<a.size)
    (f : a.carrier→R) : pad a D f j=f ((Fintype.equivFin a.carrier).symm ⟨j,h⟩) := dif_pos h

theorem pad_miss {R : Type} [Zero R] (a : Axis) (D : ℕ) (j : Fin D) (h : ¬j.val<a.size)
    (f : a.carrier→R) : pad a D f j=0 := dif_neg h

variable {B R : Type} [CommSemiring R]

inductive Gate (B R : Type) {n : ℕ} (a : Fin n→Axis) (m : Axis) where
  | constant (v : m.carrier→R)
  | input (i : B) (v : Bool→m.carrier→R)
  | affine (i j : Fin n) (c : m.carrier→R)
      (f : m.carrier→(a i).carrier→R) (g : m.carrier→(a j).carrier→R)
  | bilinear (i j : Fin n) (t : m.carrier→(a i).carrier→(a j).carrier→R)

def Gate.value {n : ℕ} {a : Fin n→Axis} {m : Axis} (x : B→Bool) (g : Gate B R a m)
    (old : (i:Fin n)→(a i).carrier→R) : m.carrier→R :=
  match g with
  | .constant v => v
  | .input i v => v (x i)
  | .affine i j c f g => fun t=>c t+(∑k,f t k*old i k)+(∑k,g t k*old j k)
  | .bilinear i j T => fun t=>∑k,∑l,T t k l*(old i k*old j l)

noncomputable def Gate.padded (D : ℕ) {n : ℕ} {a : Fin n→Axis} {m : Axis} :
    Gate B R a m→FeatureProgram.Gate B R D n
  | .constant v => .constant (pad m D v)
  | .input i v => .input i (fun b=>pad m D (v b))
  | .affine i j c f g => .affine i j (pad m D c)
      (fun t k=>pad m D (fun v=>pad (a i) D (f v) k) t)
      (fun t k=>pad m D (fun v=>pad (a j) D (g v) k) t)
  | .bilinear i j T => .bilinear i j
      (fun t k l=>pad m D (fun v=>pad (a i) D (fun b=>pad (a j) D (T v b) l) k) t)

private theorem contract_one (a : Axis) (D : ℕ) (ha : a.size≤D) (f x : a.carrier→R) :
    (∑k,pad a D f k*pad a D x k)=∑j,f j*x j := by
  simp only [←pad_mul,sum_pad a D ha]

private theorem contract_two (a b : Axis) (D : ℕ) (ha : a.size≤D) (hb : b.size≤D)
    (T : a.carrier→b.carrier→R) (x : a.carrier→R) (y : b.carrier→R) :
    (∑k,∑l,pad a D (fun j=>pad b D (T j) l) k*(pad a D x k*pad b D y l))=∑j,∑t,T j t*(x j*y t) := by
  let g (k : Fin D) (l : Fin D) := pad a D (fun j=>pad b D (fun t=>T j t*(x j*y t)) l) k
  have hh (k l : Fin D) : g k l=pad a D (fun j=>pad b D (T j) l) k*(pad a D x k*pad b D y l) := by
    by_cases hk : k.val<a.size <;> by_cases hl : l.val<b.size <;> simp [g,pad,hk,hl]
  rw [show (∑k,∑l,pad a D (fun j=>pad b D (T j) l) k*(pad a D x k*pad b D y l))=∑k,∑l,g k l by simp only [hh]]
  rw [Finset.sum_comm]
  simp only [g,sum_pad a D ha]
  rw [Finset.sum_comm]
  simp only [sum_pad b D hb]

theorem padded_gate_values {n : ℕ} {a : Fin n→Axis} {m : Axis} (D : ℕ)
    (hs : ∀i,(a i).size≤D) (x : B→Bool) (g : Gate B R a m) (old : (i:Fin n)→(a i).carrier→R) :
    FeatureProgram.Gate.value x (g.padded D) (fun i=>pad (a i) D (old i))=pad m D (g.value x old) := by
  funext k
  cases g with
  | constant v => rfl
  | input i v => rfl
  | affine i j c f g =>
    by_cases hk : k.val<m.size
    · simp [Gate.padded,Gate.value,FeatureProgram.Gate.value,pad_hit m D k hk,contract_one _ D (hs _)]
    · simp [Gate.padded,Gate.value,FeatureProgram.Gate.value,pad_miss m D k hk]
  | bilinear i j T =>
    by_cases hk : k.val<m.size
    · simp [Gate.padded,Gate.value,FeatureProgram.Gate.value,pad_hit m D k hk,contract_two _ _ D (hs _) (hs _)]
    · simp [Gate.padded,Gate.value,FeatureProgram.Gate.value,pad_miss m D k hk]

#print axioms sum_pad
#print axioms padded_gate_values

end Paper7.FeaturePadding
