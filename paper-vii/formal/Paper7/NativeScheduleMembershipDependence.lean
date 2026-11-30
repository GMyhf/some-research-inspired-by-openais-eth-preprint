import Paper7.AlgebraPermissionAtomicNormal

/-! At output width one the complete native normal form is exactly invariance
under replacing the forbidden input digits. This compares the actual
full-box construction grammar with the behavior of a supplied circuit. -/
namespace Paper7.NativeScheduleMembership
open Finset AtomicSpan AtomicArithmetic AtomicHistory AtomicProgram AtomicMobius
open AtomicCarry AtomicNecessity FinitePrecision
variable {I : Type} [DecidableEq I] {w : I→ℕ}

omit [DecidableEq I] in
theorem grade_zero (A c : ℕ) (s : Cube w) :
    mu A c s=0 ↔ low_ A c s=s := by
  constructor
  · intro hg
    apply filter_eq_self.mpr
    intro b hb
    by_contra! high
    have two : 2≤weight (idx b) A c := by
      rw [weight,if_pos high]
      exact Nat.le_self_pow (by omega : idx b-A≠0) 2
    have large : 2≤mass (weights idx A c) s :=
      two.trans (single_le_sum (fun i _ => Nat.zero_le (weights idx A c i)) hb)
    have pos : 0<mu A c s :=
      (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr (by simpa using large)
    omega
  · intro ready
    have h := filter_eq_self.mp ready
    have z : mass (weights idx A c) s=0 := by
      apply sum_eq_zero
      intro b hb
      simp [weights,weight,not_le.mpr (h b hb)]
    simp [mu,z]

def restricted (A c : ℕ) (a : Cube w→Word 1) (s : Cube w) : Word 1 :=
  if low_ A c s=s then a s else 0

theorem restrict_eval (A c : ℕ) (a : Cube w→Word 1) (x : Cube w) :
    eval (restricted A c a) x=eval a (low_ A c x) := by
  classical
  let t := low_ A c x
  have small : t⊆x := filter_subset _ _
  have same {s : Cube w} (hs : s⊆t) : low_ A c s=s :=
    filter_eq_self.mpr (fun b hb => (mem_filter.mp (hs hb)).2)
  have outside {s : Cube w} (hs : s⊆x) (hn : ¬s⊆t) : low_ A c s≠s := by
    intro h
    exact hn (fun b hb => mem_filter.mpr ⟨hs hb,filter_eq_self.mp h b hb⟩)
  change (∑s∈x.powerset,restricted A c a s)=∑s∈t.powerset,a s
  calc
    _ = ∑s∈t.powerset,restricted A c a s := by
      symm
      apply sum_subset (powerset_mono.mpr small)
      intro s hx ht
      simp only [mem_powerset] at hx ht
      simp [restricted,outside hx ht]
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      simp [restricted,same (mem_powerset.mp hs)]

def Depends (A c : ℕ) (f : Cube w→Word 1) := ∀x y,low_ A c x=low_ A c y → f x=f y

theorem one_bit [Fintype I] (L : List ℕ) (c : ℕ) (f : Cube w→Word 1) :
    Build w c Set.univ L 1 f ↔ Depends L.sum c f := by
  classical
  let a := coeff f
  have eqn (x : Cube w) : eval (restricted L.sum c a) x=f (low_ L.sum c x) :=
    (restrict_eval ..).trans (congrFun (reconstruction f) _)
  rw [AtomicNormal.original c L 1 (by decide)]
  constructor
  · intro normal
    have same : restricted L.sum c a=a := by
      funext s
      by_cases ok : low_ L.sum c s=s
      · simp [restricted,ok]
      · have pos : 1≤mu L.sum c s := Nat.pos_of_ne_zero (fun e => ok ((grade_zero ..).mp e))
        have div := normal s
        rw [min_eq_left pos] at div
        have lt := ZMod.val_lt (a s)
        change (a s).val<2 at lt
        have z : (a s).val=0 := by
          have d : 2∣(a s).val := div
          omega
        have az : a s=0 := by simpa using z
        simp [restricted,ok,az]
    intro x y h
    rw [←congrFun (reconstruction f) x,←congrFun (reconstruction f) y]
    change eval a x=eval a y
    rw [←same,eqn,eqn,h]
  · intro dep
    have eqf : eval (restricted L.sum c a)=f := by
      funext x
      apply (eqn x).trans
      apply dep
      simp [low_]
    have same : a=restricted L.sum c a := by
      change coeff f=_
      rw [←eqf,unique]
    intro s
    by_cases ok : low_ L.sum c s=s
    · simp [(grade_zero ..).mpr ok]
    · have z : coeff f s=0 := by
        change a s=0
        exact (congrFun same s).trans (if_neg ok)
      simp [z]

theorem counterexample [Fintype I] (L : List ℕ) (c : ℕ) (f : Cube w→Word 1) :
    ¬Build w c Set.univ L 1 f ↔ ∃x y, low_ L.sum c x=low_ L.sum c y ∧ f x≠f y := by
  classical
  simp only [one_bit,Depends,_root_.not_imp,not_forall]

end Paper7.NativeScheduleMembership
