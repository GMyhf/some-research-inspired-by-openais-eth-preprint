import Paper7.AlgebraTapeTime
import Paper7.AlgebraSourcePrice

/-! The bit-time theorem on the actual repeated-permission CNF,
including its positive-input witnesses and a worst-case consequence. -/

namespace Paper7.TapeInput
open OneTape PrivateMessages Finset MainAverage TourSampling HamiltonianPolynomial HCPermissions
open OrdinaryPermissions HamiltonianWitness PermanentEncoding HCSwitch
open scoped Classical BigOperators
variable {b n K:ℕ} {Γ:Type}
theorem source_decision (root:Fin (n+1)) (large:2≤n+1) (rep:Edge n→Fin K) (g:Data n):
    0<CopyCuts.countCNF root (CopyCuts.expand rep g) ↔ contains g:=by
  let G:=loopless (n+1)
  have c:=full_cube G root rep (fun e=>g e.val)
  change 0<Fintype.card (model (immutable G root (bits (fun _=>true) (fun e j=>if j=rep e then g e.val else true))))↔_
  rw [c,Fintype.card_pos_iff]
  constructor
  · rintro ⟨⟨p,hp⟩⟩
    let f:Supported G:=supportedEquiv G p
    exact ⟨⟨f.val.val,f.property⟩,(chosen_edges G (fun a z=>g (a,z)=true) p).mp hp⟩
  · rintro ⟨f,ok⟩
    letI : Nontrivial (Fin (n+1)):=Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin];omega)
    let sup:Supported G:=⟨⟨f.val,fun v=>decide_eq_true (f.property.apply_ne Set.nontrivial_univ (Set.mem_univ v)).symm⟩,f.property⟩
    let p:CycleSet (src G) (dst G):=(supportedEquiv G).symm sup
    refine ⟨⟨p,(chosen_edges G (fun a z=>g (a,z)=true) p).mpr ?_⟩⟩
    change ∀v,g (v,((supportedEquiv G) ((supportedEquiv G).symm sup)).val.val v)=true
    rw [Equiv.apply_symm_apply];exact ok

variable (loc:Edge n ↪ ℤ) (fixed:ℤ→Γ) (ink:Edge n→Bool→Γ) (start:ℤ) (init:Bits b)
  (δ:Machine b Γ) (E:(g:Data n)→Execution δ (config loc fixed ink start init g))
  (root:Fin (n+1)) (rep:Edge n→Fin K)
  (correct:∀g,(E g).answer=true↔0<CopyCuts.countCNF root (CopyCuts.expand rep g))

include correct in
theorem original (large:4096≤n+1):
    ((n+1:ℕ):ℚ)^3≤208*(b+1:ℕ)*mean (fun c:TourSampling.Cycle n=>((E (adjacency c)).steps:ℚ)):=
  cubic loc fixed ink start init δ E (fun g=>(correct g).trans (source_decision root (by omega) rep g)) large

include correct in
theorem worst_positive (large:4096≤n+1):∃p:TourSampling.Cycle n,
    CopyCuts.countCNF root (CopyCuts.expand rep (adjacency p))=1 ∧ (n+1)^3≤208*(b+1)*(E (adjacency p)).steps:=by
  letI:Nonempty (TourSampling.Cycle n):=⟨sampled 1⟩
  let f (p:TourSampling.Cycle n):ℚ:=(E (adjacency p)).steps
  obtain ⟨p,le⟩:=exists_le_mean (fun p=>-f p)
  have neg:mean (fun p=>-f p) = -mean f:=by simp [mean,Finset.sum_neg_distrib,neg_div]
  rw [neg] at le
  have mx:mean f≤f p:=by linarith only [le]
  have expected:=original loc fixed ink start init δ E root rep correct large
  have c:=expected.trans (mul_le_mul_of_nonneg_left mx (by positivity))
  refine ⟨p,TourSampling.has_one root (by omega) rep p,?_⟩
  dsimp only [f] at c;exact_mod_cast c

#print axioms source_decision
#print axioms original
#print axioms worst_positive
end Paper7.TapeInput
