import Paper7.MainLayoutBalance

/-! A simultaneous selection theorem over actual finite label assignments.
The two collision energies are normalized before averaging so their two
width guarantees hold for the same choice. -/

namespace Paper7.MainLayout
open scoped BigOperators
open MainAverage

private theorem sqrt_free (x m d t:ℚ) (md:0≤m) (dd:0<d)
    (capacity:2*t*d^2≤m^2) (energy:(x-m/d)^2≤2*t) : d*x≤2*m := by
  have hi : 2*t≤(m/d)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos dd)]
    exact capacity
  by_contra! big
  have less : m/d < x-m/d := by
    have h : (2*m)/d<x := (div_lt_iff₀ dd).2 (by linarith)
    rw [mul_div_assoc] at h
    linarith
  have bad := mul_self_lt_mul_self (div_nonneg md dd.le) less
  nlinarith

private theorem each_energy {a b p q:ℚ} (a0:0≤a) (b0:0≤b) (p0:0<p) (q0:0<q)
    (joint:a/p+b/q≤2) : a≤2*p ∧ b≤2*q := by
  exact ⟨(div_le_iff₀ p0).mp (by linarith [div_nonneg b0 q0.le]),
    (div_le_iff₀ q0).mp (by linarith [div_nonneg a0 p0.le])⟩

variable {T A V F I : Type} [Fintype T] [DecidableEq T] [Nonempty T]
variable [Fintype A] [DecidableEq A] [Inhabited A]
variable [Fintype V] [DecidableEq V] [Nonempty V] [Fintype F] [DecidableEq F]
variable [Fintype I] [Nonempty I]

noncomputable def repair (f:I→F) (d:F→T→A) (g:F) : T→A :=
  if ∃j,f j=g then d g else fun _ => default

noncomputable def objective (v:I→V) (f:I→F) (bv bf:ℕ) (p:Scenarios T A V F) : ℚ :=
  energy (joint v f p.1 p.2)/((Fintype.card I:ℚ)*(bv+bf:ℕ))+
    (∑t,energy (fun x => p.1 x t))/((Fintype.card T:ℚ)*Fintype.card V)

theorem selected_bounds (v:I→V) (f:I→F) (bv bf:ℕ) (positive:0<bv+bf)
    (hv:∀x,Fintype.card {j:I // v j=x}≤bv) (hf:∀x,Fintype.card {j:I // f j=x}≤bf)
    (binBudget:2*(bv+bf)*(Fintype.card (Label T A))^2≤Fintype.card I)
    (siteBudget:2*Fintype.card T*(Fintype.card A)^2≤Fintype.card V)
    (p:Scenarios T A V F) (selected:objective v f bv bf p≤mean (objective (T := T) (A := A) v f bv bf)) :
    (∀g,(∀j,f j≠g)→∀t,repair f p.2 g t=default) ∧
    (∀u,Fintype.card (Label T A)*multiplicity v f p.1 (repair f p.2) u≤2*Fintype.card I) ∧
    (∀t g,Fintype.card A*Fintype.card {x:V // p.1 x t=g}≤2*Fintype.card V) := by
  classical
  let M : ℚ := Fintype.card I
  let n : ℚ := Fintype.card V
  let Q : ℚ := Fintype.card T
  let D : ℚ := Fintype.card (Label T A)
  let r : ℚ := Fintype.card A
  let b : ℚ := (bv+bf:ℕ)
  let phi (p:Scenarios T A V F) := energy (joint v f p.1 p.2)
  let xi (p:Scenarios T A V F) := ∑t,energy (fun x => p.1 x t)
  have m0 : 0<M := by dsimp [M]; exact_mod_cast Fintype.card_pos (α := I)
  have n0 : 0<n := by dsimp [n]; exact_mod_cast Fintype.card_pos (α := V)
  have q0 : 0<Q := by dsimp [Q]; exact_mod_cast Fintype.card_pos (α := T)
  have d0 : 0<D := by dsimp [D]; exact_mod_cast Fintype.card_pos (α := Label T A)
  have r0 : 0<r := by dsimp [r]; exact_mod_cast Fintype.card_pos (α := A)
  have b0 : 0<b := by dsimp [b]; exact_mod_cast positive
  have s1 := mul_pos m0 b0
  have s2 := mul_pos q0 n0
  have bin : 2*b*D^2≤M := by dsimp [b,D,M]; exact_mod_cast binBudget
  have site : 2*Q*r^2≤n := by dsimp [Q,r,n]; exact_mod_cast siteBudget
  have cost1 : mean phi≤M*b := incidence_energy v f bv bf hv hf
  have cost2 : mean xi≤Q*n := all_sites_energy
  change phi p/(M*b)+xi p/(Q*n)≤mean (fun z:Scenarios T A V F => phi z/(M*b)+xi z/(Q*n)) at selected
  rw [mean_add,mean_div,mean_div] at selected
  have normalized : phi p/(M*b)+xi p/(Q*n)≤2 := by
    have h1 := (div_le_iff₀ s1).2 (by simpa using cost1 : mean phi ≤ 1*(M*b))
    have h2 := (div_le_iff₀ s2).2 (by simpa using cost2 : mean xi ≤ 1*(Q*n))
    linarith
  have nn (t:T) : 0≤energy (fun x => p.1 x t) := energy_nonneg _
  obtain ⟨pc,xc⟩ := each_energy (energy_nonneg _) (Finset.sum_nonneg (fun t _ => nn t)) s1 s2 normalized
  let fixed := repair f p.2
  have inScope (i:I) : fixed (f i)=p.2 (f i) := if_pos ⟨i,rfl⟩
  have same : joint v f p.1 fixed=joint v f p.1 p.2 := by
    funext i t
    simp [joint,inScope]
  change (∀g,(∀j,f j≠g)→∀t,fixed g t=default) ∧ _
  refine ⟨fun g absent t => ?_,fun u => ?_,fun t g => ?_⟩
  · simp [fixed,repair,not_exists.mpr absent]
  · have sq : (mass (joint v f p.1 p.2) u-M/D)^2≤2*(M*b) := (energy_term _ _).trans pc
    have cap : 2*(M*b)*D^2≤M^2 := by nlinarith [mul_le_mul_of_nonneg_left bin m0.le]
    have h := sqrt_free _ M D (M*b) m0.le d0 cap sq
    rw [mass_card] at h
    unfold multiplicity Fiber
    change Fintype.card (Label T A)*Fintype.card {i:I // joint v f p.1 fixed i=u}≤2*Fintype.card I
    rw [same]
    dsimp [M,D] at h
    exact_mod_cast h
  · have sq : (mass (fun x => p.1 x t) g-n/r)^2≤2*(Q*n) :=
      (energy_term _ _).trans ((Finset.single_le_sum (f := fun s => energy (fun x => p.1 x s))
        (fun s _ => nn s) (Finset.mem_univ t)).trans xc)
    have cap : 2*(Q*n)*r^2≤n^2 := by nlinarith [mul_le_mul_of_nonneg_left site n0.le]
    have h := sqrt_free _ n r (Q*n) n0.le r0 cap sq
    rw [mass_card] at h
    dsimp [r,n] at h
    exact_mod_cast h

theorem balanced_labels (v:I→V) (f:I→F) (bv bf:ℕ) (positive:0<bv+bf)
    (hv:∀x,Fintype.card {j:I // v j=x}≤bv) (hf:∀x,Fintype.card {j:I // f j=x}≤bf)
    (binBudget:2*(bv+bf)*(Fintype.card (Label T A))^2≤Fintype.card I)
    (siteBudget:2*Fintype.card T*(Fintype.card A)^2≤Fintype.card V) :
    ∃ (a:V→T→A) (d:F→T→A),
      (∀g,(∀j,f j≠g)→∀t,d g t=default) ∧
      (∀u,Fintype.card (Label T A)*multiplicity v f a d u≤2*Fintype.card I) ∧
      (∀t g,Fintype.card A*Fintype.card {x:V // a x t=g}≤2*Fintype.card V) := by
  obtain ⟨p,good⟩ := exists_le_mean (objective (T := T) (A := A) v f bv bf)
  exact ⟨p.1,repair f p.2,selected_bounds v f bv bf positive hv hf binBudget siteBudget p good⟩

end Paper7.MainLayout

#print axioms Paper7.MainLayout.balanced_labels
