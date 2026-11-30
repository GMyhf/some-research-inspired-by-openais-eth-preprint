import Paper7.FinitePrecisionGuardedControl

/-! Conditional dispatch composes with the same common phase basis and
the same global precision budget. No branch is tested for divisibility
on an input that does not reach it. -/

namespace Paper7.CorrelatedDegree

open MvPolynomial TruncatedProbeMenu FinitePrecision PromisePrecision

variable {I S : Type} [Fintype I] [Fintype S]

theorem guarded_phase (raw : I→S→Base) (P c : ℕ) (L : List ℕ) (q a : ℕ)
    (budget : a+q≤P)
    (b : (stageVars raw P c L→Word c)→ℕ) (caps : ∀t,b t≤a)
    (num : ∀t : stageVars raw P c L→Word c,S→Word (b t+q))
    (programs : ∀t,Guarded (stageRaw raw P c L) c
      (fun s=>∀i,reduce c (stageRaw raw P c L i s)=t i) (b t+q) (num t))
    (legal : ∀t s,(∀i,reduce c (stageRaw raw P c L i s)=t i) → 2^(b t)∣(num t s).val) :
    Cellwise (stageRaw raw P c (a::L)) c q
      (fun s=>publicShift q (b (selectedClass (stageRaw raw P c L) c s))
        (num (selectedClass (stageRaw raw P c L) c s) s)) := by
  let g:=stageRaw raw P c L
  have paths : ∀t : stageVars raw P c L→Word c,∃Q : MvPolynomial (stageVars raw P c L) Base,
      ∀s,(∀i,reduce c (g i s)=t i) → reduce (b t+q) (eval (fun i=>g i s) Q)=num t s := by
    intro t
    obtain ⟨Q,hQ⟩:=(programs t).cellwise t
    exact ⟨Q,fun s hs=>hQ s hs hs⟩
  have high := padded_cells g c q a b caps num paths
  obtain ⟨u,hu,eu⟩ := stage_degree raw P c L (a+q) budget high
  have eq : ∀s,reduce (q+a) (u s)=reduce (q+a) (scale a (branchQuotient g c q b num) s) := by
    intro s
    rw [Nat.add_comm q a,eu,padded_exact g c q a b caps num legal]
    rfl
  obtain ⟨v,hv,ev⟩ := quotient_degree raw _ q a hu eq
  apply lattice_cellwise raw _ c q hv
  intro s
  rw [ev]
  exact map_natCast (reduce q) _

#print axioms guarded_phase

end Paper7.CorrelatedDegree
