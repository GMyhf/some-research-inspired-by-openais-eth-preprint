import Paper7.WordMultiTapeFlatExecution

/-! Relocate the storage of a Boolean row program. Input pins may alias.
Only destination addresses must lie in an injective region separated
from the external read addresses. -/
namespace Paper7.WordSimulation.MultiTape.Flat
open Interpreter

def relocate (p : ℕ→ℕ) (r : Row) : Row := ⟨p r.first,p r.second,p r.dst,r.lut⟩

def Corresponds (p : ℕ→ℕ) (physical logical : ℤ→Bool) := ∀i : ℕ,physical (p i)=logical i

theorem relocated_write (p : ℕ→ℕ) (r : Row) (m v : ℤ→Bool) (h : Corresponds p m v)
    (separate : ∀j,p j=p r.dst→j=r.dst) : Corresponds p (writeRow 0 m (relocate p r)) (writeRow 0 v r) := by
  intro j
  by_cases e : j=r.dst
  · subst j;simp [writeRow,relocate,Function.update_apply,h r.first,h r.second]
  · have other : p j≠p r.dst:=fun x=>e (separate j x)
    simpa [writeRow,relocate,e,other] using h j

theorem relocated (p : ℕ→ℕ) (rs : List Row) (m v : ℤ→Bool) (h : Corresponds p m v)
    (separate : ∀r∈rs,∀j,p j=p r.dst→j=r.dst) : Corresponds p (rows 0 m (rs.map (relocate p))) (rows 0 v rs) := by
  induction rs generalizing m v with
  | nil=>exact h
  | cons r rs ih=>
    exact ih _ _ (relocated_write p r m v h (separate r List.mem_cons_self))
      (fun a h'=>separate a (List.mem_cons_of_mem _ h'))

def addresses (pins : Fin n→ℕ) (base j : ℕ) := if h : j<n then pins ⟨j,h⟩ else base+(j-n)

theorem addresses_interior (pins : Fin n→ℕ) (base : ℕ) (fit : ∀i,pins i<base)
    (dst : ℕ) (hd : n≤dst) (j : ℕ) (h : addresses pins base j=addresses pins base dst) : j=dst := by
  by_cases e : j<n
  · have bound:=fit ⟨j,e⟩
    simp [addresses,e,Nat.not_lt.mpr hd] at h
    omega
  · simp [addresses,e,Nat.not_lt.mpr hd] at h
    omega

def logical (p : ℕ→ℕ) (m : ℤ→Bool) (z : ℤ) := m (p z.toNat)

theorem placed (pins : Fin n→ℕ) (base : ℕ) (fit : ∀i,pins i<base) (rs : List Row) (inside : Above n rs) (m : ℤ→Bool) :
    Corresponds (addresses pins base) (rows 0 m (rs.map (relocate (addresses pins base))))
      (rows 0 (logical (addresses pins base) m) rs) := by
  apply relocated
  · intro j;simp [logical]
  · intro r hr;exact addresses_interior pins base fit r.dst (inside _ hr)

end Paper7.WordSimulation.MultiTape.Flat
#print axioms Paper7.WordSimulation.MultiTape.Flat.placed
