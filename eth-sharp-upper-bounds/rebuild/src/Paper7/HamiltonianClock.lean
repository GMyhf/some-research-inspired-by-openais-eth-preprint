import Paper7.FiniteThreshold
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The actual nonwrapping clock certificate for a directed cycle cover.
The arc entering the fixed root is the only exempt arc. Every accepting
cover is one spanning cycle, and the entire clock vector is unique. -/

namespace Paper7.HamiltonianClock

open Equiv

variable {V : Type*} [Fintype V]

def Legal (f : Perm V) (root : V) (D : V → ℕ) : Prop :=
  D root=0 ∧ ∀ v, f v≠root → D (f v)=D v+1

omit [Fintype V] in
theorem reachable (f : Perm V) (root : V) (D : V → ℕ) (hD : Legal f root D)
    (v : V) : (f^(D v)) root=v := by
  classical
  have h : ∀ n v, D v=n → (f^n) root=v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v hv
      by_cases he : v=root
      · subst v
        rw [hD.1] at hv
        subst n
        rfl
      · have hs := hD.2 (f.symm v) (by simpa using he)
        simp only [Equiv.apply_symm_apply] at hs
        have hl : D (f.symm v)<n := by omega
        have hr := ih (D (f.symm v)) hl (f.symm v) rfl
        have hn : n=D (f.symm v)+1 := by omega
        rw [hn,pow_succ',Perm.mul_apply,hr]
        exact f.apply_symm_apply v
  exact h (D v) v rfl

omit [Fintype V] in
theorem spanning (f : Perm V) (root : V) (D : V → ℕ) (hD : Legal f root D) :
    f.IsCycleOn Set.univ := by
  have hr (v : V) : f.SameCycle root v := by
    refine ⟨(D v : ℤ),?_⟩
    simpa only [zpow_natCast] using reachable f root D hD v
  refine ⟨?_,?_⟩
  · exact ⟨fun _ _ => trivial,fun _ _ _ _ h => f.injective h,
      fun v _ => ⟨f.symm v,trivial,f.apply_symm_apply v⟩⟩
  · intro a _ b _
    exact (hr a).symm.trans (hr b)

noncomputable def orbit (f : Perm V) (root : V) (hf : f.IsCycleOn Set.univ) :
    Fin (Fintype.card V) ≃ V := Equiv.ofBijective (fun k => (f^k.val) root) (by
  have hc : f.IsCycleOn (Finset.univ : Finset V) := by simpa using hf
  constructor
  · intro a b hab
    have hm := (hc.pow_apply_eq_pow_apply (Finset.mem_univ root)).mp hab
    apply Fin.ext
    change a.val % Fintype.card V=b.val % Fintype.card V at hm
    simpa only [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using hm
  · intro v
    obtain ⟨n,hn,he⟩ := hc.exists_pow_eq (Finset.mem_univ root) (Finset.mem_univ v)
    exact ⟨⟨n,by simpa using hn⟩,he⟩)

noncomputable def position (f : Perm V) (root : V) (hf : f.IsCycleOn Set.univ) : V → ℕ :=
  fun v => ((orbit f root hf).symm v).val

theorem position_lt (f : Perm V) (root : V) (hf : f.IsCycleOn Set.univ) (v : V) :
    position f root hf v<Fintype.card V := ((orbit f root hf).symm v).isLt

theorem position_orbit (f : Perm V) (root : V) (hf : f.IsCycleOn Set.univ)
    (n : ℕ) (hn : n<Fintype.card V) : position f root hf ((f^n) root)=n := by
  exact congrArg Fin.val ((orbit f root hf).symm_apply_apply ⟨n,hn⟩)

theorem orbit_position (f : Perm V) (root : V) (hf : f.IsCycleOn Set.univ) (v : V) :
    (f^(position f root hf v)) root=v := (orbit f root hf).apply_symm_apply v

theorem position_legal (f : Perm V) (root : V) (hf : f.IsCycleOn Set.univ) :
    Legal f root (position f root hf) := by
  have hpos : 0<Fintype.card V := Fintype.card_pos_iff.mpr ⟨root⟩
  have hc : f.IsCycleOn (Finset.univ : Finset V) := by simpa using hf
  constructor
  · simpa using position_orbit f root hf 0 hpos
  · intro v hv
    let n := position f root hf v
    have hn : n<Fintype.card V := position_lt f root hf v
    have he : (f^(n+1)) root=f v := by
      rw [pow_succ',Perm.mul_apply,orbit_position]
    have hs : n+1<Fintype.card V := by
      by_contra hh
      have hN : n+1=Fintype.card V := by omega
      have hz := hc.pow_card_apply (Finset.mem_univ root)
      have hz' : (f^Fintype.card V) root=root := by simpa using hz
      exact hv (he.symm.trans (hN ▸ hz'))
    rw [← he,position_orbit f root hf (n+1) hs]

theorem clock_unique (f : Perm V) (root : V) (hf : f.IsCycleOn Set.univ)
    (D : V → ℕ) (hD : Legal f root D) : D=position f root hf := by
  have hc : f.IsCycleOn (Finset.univ : Finset V) := by simpa using hf
  have h (n : ℕ) (hn : n<Fintype.card V) : D ((f^n) root)=n := by
    induction n with
    | zero => exact hD.1
    | succ n ih =>
      have hne : (f^(n+1)) root≠root := by
        intro he
        have hd := (hc.pow_apply_eq (Finset.mem_univ root)).mp he
        have hd' : Fintype.card V∣n+1 := by simpa using hd
        have := Nat.le_of_dvd (by omega : 0<n+1) hd'
        omega
      have hr := hD.2 ((f^n) root) (by
        simpa only [pow_succ',Perm.mul_apply] using hne)
      rw [← Perm.mul_apply,← pow_succ',ih (by omega)] at hr
      exact hr
  funext v
  have hv := h (position f root hf v) (position_lt f root hf v)
  rwa [orbit_position] at hv

theorem clock_iff_spanning (f : Perm V) (root : V) :
    (∃ D, Legal f root D) ↔ f.IsCycleOn Set.univ := by
  constructor
  · rintro ⟨D,hD⟩
    exact spanning f root D hD
  · intro hf
    exact ⟨position f root hf,position_legal f root hf⟩

def BitLegal (f : Perm V) (root : V) (k : ℕ) (D : V → Fin k → Bool) : Prop :=
  Legal f root (fun v => FiniteThreshold.number (D v))

theorem bits_unique (f : Perm V) (root : V) (k : ℕ)
    (D E : V → Fin k → Bool) (hD : BitLegal f root k D) (hE : BitLegal f root k E) :
    D=E := by
  have hf := spanning f root _ hD
  have hd := clock_unique f root hf _ hD
  have he := clock_unique f root hf _ hE
  funext v
  apply FiniteThreshold.number_injective k
  exact congrFun (hd.trans he.symm) v

/-- A prescribed binary width is sufficient as soon as it can hold the
positions 0,...,N-1. No unused clock choices or wraparound cycles survive. -/
theorem binary_clock (f : Perm V) (root : V) (k : ℕ) (hk : Fintype.card V≤2^k) :
    (∃! D : V → Fin k → Bool, BitLegal f root k D) ↔ f.IsCycleOn Set.univ := by
  constructor
  · rintro ⟨D,hD,_⟩
    exact spanning f root _ hD
  · intro hf
    let D := fun v => FiniteThreshold.digits k (position f root hf v)
    have he : (fun v => FiniteThreshold.number (D v))=position f root hf := by
      funext v
      exact FiniteThreshold.number_digits _ _ ((position_lt f root hf v).trans_le hk)
    have hD : BitLegal f root k D := by
      unfold BitLegal
      rw [he]
      exact position_legal f root hf
    exact ⟨D,hD,fun E hE => bits_unique f root k E D hE hD⟩

#print axioms reachable
#print axioms spanning
#print axioms position_legal
#print axioms clock_unique
#print axioms binary_clock

end Paper7.HamiltonianClock
