import Paper7.CircuitBlocksSparseCSPBarrier

noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open QueryBarrier
open scoped BigOperators

theorem spike_counts (w:ℕ) (a:Fin w→Bool) :
    (single w).count (singlePred zeroTable)=0 ∧ (single w).count (singlePred (singletonTable a))=1 := by
  classical
  constructor
  · apply Nat.eq_zero_of_not_pos;intro yes
    obtain ⟨_,bad⟩:=(single_positive _).mp yes;cases bad
  · let U:={x:Fin w→Bool//(single w).valid (singlePred (singletonTable a)) x}
    have at_ (z:U):z.val=a:=by simpa [singletonTable] using (single_correct _ _).mp z.property
    letI : Unique U :=
      { default:=⟨a,(single_correct _ _).mpr (by simp [singletonTable])⟩
        uniq:=fun x=>Subtype.ext (at_ x) }
    change Nat.card U=1;rw [Nat.card_eq_fintype_card,Fintype.card_unique]

theorem randomized_black_box {Ω β:Type} [Fintype Ω] (w:ℕ) (μ:Ω→ℝ) (hμ:∀ω,0≤μ ω)
    (t:Ω→Protocol (Fin w→Bool) β) (ε:ℝ)
    (no_ : ∀F,(single w).count (singlePred F)=0→acceptProb μ t F≤ε)
    (yes : ∀F,(single w).count (singlePred F)=1→1-ε≤acceptProb μ t F):
    (∀a,1-2*ε≤hitProb μ t a) ∧ (1-2*ε)*(2:ℝ)^w≤∑ω,μ ω*((t ω).footprint zeroTable).card := by
  have no:=no_ zeroTable (spike_counts w (fun _=>false)).1
  have all_ (a:Fin w→Bool):1-2*ε≤hitProb μ t a:=
    correct_singleton_hit_probability μ hμ t ε a no (yes _ (spike_counts w a).2)
  refine ⟨all_,?_⟩
  rw [←total_hit_probability]
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun (a:Fin w→Bool) _=>all_ a)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm ((2:ℝ)^w)] using q

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.randomized_black_box
