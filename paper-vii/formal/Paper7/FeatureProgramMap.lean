import Paper7.FeatureProgram

namespace Paper7.FeatureProgram

open SharedCircuit

variable {B R S : Type*} {d : ℕ}

def Gate.map (φ : R → S) {n : ℕ} : Gate B R d n → Gate B S d n
  | .constant c => .constant (φ ∘ c)
  | .input i v => .input i (fun b j => φ (v b j))
  | .affine a b c A D => .affine a b (φ ∘ c) (fun j k => φ (A j k)) (fun j k => φ (D j k))
  | .bilinear a b T => .bilinear a b (fun j k l => φ (T j k l))

def map (φ : R → S) : {n : ℕ} → Program (Gate B R d) n → Program (Gate B S d) n
  | _, .empty => .empty
  | _, .push p g => .push (map φ p) (g.map φ)

theorem erase_map (φ : R → S) {n : ℕ} (p : Program (Gate B R d) n) : erase (map φ p)=erase p := by
  induction p with
  | empty => rfl
  | push p g ih => cases g <;> simp [map,erase,Gate.map,Gate.shape,ih]

variable [CommSemiring R] [CommSemiring S]

theorem gate_value_map (φ : R →+* S) {n : ℕ} (g : Gate B R d n)
    (x : B → Bool) (old : Fin n → Fin d → R) (j : Fin d) :
    Gate.value x (g.map φ) (fun i k => φ (old i k)) j=φ (Gate.value x g old j) := by
  cases g <;> simp [Gate.map,Gate.value,map_sum,map_add,map_mul,Function.comp_def]

theorem values_map (φ : R →+* S) {n : ℕ} (p : Program (Gate B R d) n)
    (x : B → Bool) (i : Fin n) (j : Fin d) : values (map φ p) x i j=φ (values p x i j) := by
  induction p generalizing j with
  | empty => exact i.elim0
  | push p g ih =>
    refine Fin.cases ?_ (fun k => ih k j) i
    change Gate.value x (g.map φ) (values (map φ p) x) j=φ (Gate.value x g (values p x) j)
    have he : values (map φ p) x=fun a k => φ (values p x a k) := funext fun a => funext (ih a)
    rw [he]
    exact gate_value_map φ g x (values p x) j

#print axioms erase_map
#print axioms values_map

end Paper7.FeatureProgram
