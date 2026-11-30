import Paper7.NativeRationalD2Values

/-! A graph-degree bound for every true rational port word. Without
knowing the contracted output in advance, the common denominator lemma
bounds both reduced coordinates using only public graph dimensions and
declared local heights, including nonreduced source fractions. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeDfsLeaf.OwnerFile
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeRational
open scoped BigOperators

def Given.automatic (x:Given):=unknownHeight x.g.E (degree x.g) x.H
def Given.withB (x:Given) (B:ℕ):Given:={x with B:=B}
def Problem.automatic (p:Problem):Problem:=
  ⟨p.x.withB p.x.automatic,p.num,p.den,p.num_bound,p.positive,p.den_bound⟩

def Problem.network (p:Problem):NativeNetwork.Net ℚ:=fromPorts p.x.g.x p.x.g.y
    (fun j=>p.rational (Fin.castAdd p.x.g.H j)) (fun j=>p.rational (Fin.natAdd p.x.g.V j))

theorem graph_value (p:Problem):NativeNetwork.contraction p.network=p.Z:=by
  unfold NativeNetwork.contraction Problem.Z
  apply Finset.sum_congr
  · ext σ;simp only [Finset.mem_univ]
  intro σ _
  apply (mask_product p.x.g.x p.x.g.y _ _ σ).symm.trans
  apply Finset.prod_congr rfl;intro i _
  have z:=combined_port (problem ⟨p.x.g,3,p.x.source⟩ p.integer).geom p.rational σ i
  exact z.trans (congrArg (p.rational i) (actual_port p.x 3 p.integer σ i))

theorem arity_bound (x:Given) (i:Fin x.count):x.arity i≤degree x.g:=by
  refine Fin.addCases (fun v=>?_) (fun v=>?_) i
  · rw [Given.arity,Fin.addCases_left];exact (extent x.g.x v).trans ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
  · rw [Given.arity,Fin.addCases_right];exact (extent x.g.y v).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

theorem reduced_bounds (a:ℤ) (d:ℕ) (hd:0<d):
    ((a:ℚ)/(d:ℚ)).num.natAbs≤a.natAbs ∧ ((a:ℚ)/(d:ℚ)).den≤d:=by
  have nz:(d:ℤ)≠0:=by exact_mod_cast hd.ne'
  have eq:(a:ℚ)/(d:ℚ)=Rat.divInt a (d:ℤ):=by rw [Rat.divInt_eq_div,Int.cast_natCast]
  rw [eq];constructor
  · by_cases zero:a=0
    · subst a;simp only [Rat.zero_divInt,Rat.num_zero,Int.natAbs_zero,le_refl]
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr zero) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a nz))
  · exact Nat.le_of_dvd hd (by exact_mod_cast Rat.den_dvd a (d:ℤ))

theorem auto_height (p:Problem):p.Z.num.natAbs≤2^p.x.automatic ∧ p.Z.den≤2^p.x.automatic:=by
  let q:=fun (i:Fin p.x.count) (u:Fin (p.x.arity i)→Bool)=>(p.num i u:ℚ)/(p.den i u:ℚ)
  have h (i:Fin p.x.count) (u:Fin (p.x.arity i)→Bool): (q i u).num.natAbs≤2^(p.x.bounds i) ∧
      (q i u).den≤2^(p.x.bounds i):=by
    have bounded:=reduced_bounds (p.num i u) (p.den i u) (p.positive i u)
    exact ⟨bounded.1.trans (p.num_bound i u),bounded.2.trans (p.den_bound i u)⟩
  exact original_unknown_height p.x.arity p.x.bounds q (fun i σ=>readPort (p.x.spins σ i)) (degree p.x.g)
    (arity_bound p.x) (fun i a=>(h i a).1) (fun i a=>(h i a).2)

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.auto_height
