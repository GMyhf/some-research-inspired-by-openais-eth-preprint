import Paper7.HamiltonianVerifier

namespace Paper7.HamiltonianWitness

open HamiltonianVerifier MatchingPermutation

variable {E : Type} [DecidableEq E] [Fintype E] {N k : ℕ}

abbrev CoverSet (src dst : E → Fin N) := {z : E → Bool // Cover src dst z}
abbrev CycleSet (src dst : E → Fin N) :=
  {z : CoverSet src dst // (perm src dst z.val z.property).IsCycleOn Set.univ}
abbrev Clocked (src dst : E → Fin N) (root : Fin N) (k : ℕ) :=
  (z : CoverSet src dst) ×
    {D : Fin N → Fin k → Bool // HamiltonianClock.BitLegal (perm src dst z.val z.property) root k D}

noncomputable instance cycleFintype (src dst : E → Fin N) : Fintype (CycleSet src dst) :=
  Fintype.ofFinite _

noncomputable instance clockedFintype (src dst : E → Fin N) (root : Fin N) (k : ℕ) :
    Fintype (Clocked src dst root k) := Fintype.ofFinite _

abbrev Accepted (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) :=
  {x : Input E N k → Bool // (compile src dst out incoming root edges).eval x=true}

noncomputable instance acceptedFintype (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (k : ℕ) :
    Fintype (Accepted src dst out incoming root edges k) := Fintype.ofFinite _

noncomputable def splitEquiv (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v) :
    Accepted src dst out incoming root edges k ≃ Clocked src dst root k where
  toFun x := by
    have hx := (compile_correct src dst out incoming root edges hE hout hin x.val).mp x.property
    exact ⟨⟨edge x.val,hx.1⟩,⟨clock x.val,(clock_iff src dst root _ hx.1 _).mp hx.2⟩⟩
  invFun p := ⟨Sum.elim p.1.val (fun a => p.2.val a.1 a.2),by
    apply (compile_correct src dst out incoming root edges hE hout hin _).mpr
    exact ⟨p.1.property,(clock_iff src dst root _ p.1.property _).mpr p.2.property⟩⟩
  left_inv x := by
    apply Subtype.ext
    funext a
    cases a <;> rfl
  right_inv p := by
    rcases p with ⟨⟨z,hz⟩,⟨D,hD⟩⟩
    rfl

noncomputable def clocks (src dst : E → Fin N) (root : Fin N) (hk : N≤2^k)
    (z : CycleSet src dst) : Fin N → Fin k → Bool :=
  ((HamiltonianClock.binary_clock (perm src dst z.val.val z.val.property) root k
    (by simpa using hk)).mpr z.property).choose

omit [DecidableEq E] [Fintype E] in
theorem clocks_legal (src dst : E → Fin N) (root : Fin N) (hk : N≤2^k)
    (z : CycleSet src dst) :
    HamiltonianClock.BitLegal (perm src dst z.val.val z.val.property) root k (clocks src dst root hk z) :=
  ((HamiltonianClock.binary_clock (perm src dst z.val.val z.val.property) root k
    (by simpa using hk)).mpr z.property).choose_spec.1

noncomputable def forgetEquiv (src dst : E → Fin N) (root : Fin N) (hk : N≤2^k) :
    Clocked src dst root k ≃ CycleSet src dst where
  toFun p := ⟨p.1,HamiltonianClock.spanning (perm src dst p.1.val p.1.property) root
    (fun v => FiniteThreshold.number (p.2.val v)) p.2.property⟩
  invFun z := ⟨z.val,⟨clocks src dst root hk z,clocks_legal src dst root hk z⟩⟩
  left_inv p := by
    refine Sigma.ext ?_ ?_
    · rfl
    apply heq_of_eq
    apply Subtype.ext
    exact HamiltonianClock.bits_unique _ root k _ _ (clocks_legal _ _ _ hk _) p.2.property
  right_inv z := rfl

noncomputable def cycleEquiv (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (hk : N≤2^k) : Accepted src dst out incoming root edges k ≃ CycleSet src dst :=
  (splitEquiv src dst out incoming root edges hE hout hin).trans (forgetEquiv src dst root hk)

variable {R : Type*} [AddCommMonoid R]

theorem weighted_verifier (src dst : E → Fin N) (out incoming : Fin N → List E)
    (root : Fin N) (edges : List E) (hE : ∀ e, e∈edges)
    (hout : ∀ v e, e∈out v ↔ src e=v) (hin : ∀ v e, e∈incoming v ↔ dst e=v)
    (hk : N≤2^k) (weight : (E → Bool) → R) :
    (∑ x : Accepted src dst out incoming root edges k, weight (edge x.val))=
      ∑ z : CycleSet src dst, weight z.val.val := by
  exact Fintype.sum_equiv (cycleEquiv src dst out incoming root edges hE hout hin hk)
    _ _ (fun _ => rfl)

#print axioms splitEquiv
#print axioms clocks_legal
#print axioms forgetEquiv
#print axioms cycleEquiv
#print axioms weighted_verifier

end Paper7.HamiltonianWitness
