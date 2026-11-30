import Paper7.AlgebraNativeCommonCuts
import Paper7.AlgebraRouteBias

/-! Whole-owner group cuts with real marginal load bounds admit one
physical restriction with linearly many crossings at every coordinate. -/

namespace Paper7.NativePortGrid

open CopyCuts SourceSampling RouteBias SourceUnions HeavyWords WordMoments MainAverage
open scoped Classical BigOperators
noncomputable section

variable {N K u v : ℕ} {A B : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Nonempty (Fin K)]

omit [Nonempty (Fin K)] in
theorem population_of_mean [Nonempty (Port N K)] {Q : Type} [Fintype Q]
    (cut : Q→Port N K→Bool) (q : Q)
    (lower : (1:ℚ)/10≤mean (fun p=>one (cut q p)))
    (upper : mean (fun p=>one (cut q p))≤9/10) :
    (Fintype.card (Edge N) : ℚ)*K/10≤population (fun q e j=>cut q (e,j)) q ∧
      population (fun q e j=>cut q (e,j)) q≤9*Fintype.card (Edge N)*K/10 := by
  have pos : (0:ℚ)<Fintype.card (Port N K) := by exact_mod_cast Fintype.card_pos
  have eq : (∑p : Port N K,one (cut q p))=population (fun q e j=>cut q (e,j)) q := by
    rw [Fintype.sum_prod_type];rfl
  unfold mean at lower upper
  rw [eq] at lower upper
  have l:=(le_div_iff₀ pos).mp lower
  have h:=(div_le_iff₀ pos).mp upper
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at l h
  constructor <;> nlinarith

theorem owner_coordinates (root : Fin N) (large : 4000≤N)
    (x : Port N K→Word u A) (y : Port N K→Word v B)
    (main : ∀w,Fintype.card A^(u+1)*size x w≤19*Fintype.card (Port N K))
    (appendix : ∀w,Fintype.card B^(v+1)*size y w≤38*Fintype.card (Port N K))
    (manyA : 22≤Fintype.card A) (manyB : 43≤Fintype.card B)
    (copyRoom : 100*(u+1+(v+1))≤N*(N-1))
    (negligible : 262144000*(Nat.clog 2 (u+1+(v+1))+1)≤N) :
    ∃(U : Fin (u+1)→Finset A) (V : Fin (v+1)→Finset B)
      (rep : Edge N→Fin K) (fit : 4*(N/8000)≤N) (σ : Equiv.Perm (Fin N))
      (pick : Fin (N/8000)→Bool→Fin 3),∀q : Coordinates u v,
      ∃(m : ℕ) (ι : Fin m ↪ Fin (N/8000)),
      (∀i,cut x y U V q (SwitchDigitCNF.pin (by omega : 2≤N) fit σ pick rep (ι i) false)≠
        cut x y U V q (SwitchDigitCNF.pin (by omega : 2≤N) fit σ pick rep (ι i) true)) ∧
      N≤262144000*m := by
  have edgePositive : 0<Fintype.card (Edge N) := by
    rw [edge_card];exact Nat.mul_pos (by omega) (by omega)
  letI : Nonempty (Edge N) := Fintype.card_pos_iff.mp edgePositive
  obtain ⟨U,hu⟩:=groups x 19 main (by omega)
  obtain ⟨V,hv⟩:=groups y 38 appendix (by omega)
  have balanced (q : Coordinates u v) :
      (1:ℚ)/10≤mean (fun p=>one (cut x y U V q p)) ∧
      mean (fun p=>one (cut x y U V q p))≤9/10 := by
    cases q with
    | inl i=>exact hu i
    | inr i=>exact hv i
  have population (q : Coordinates u v) := population_of_mean (cut x y U V) q (balanced q).1 (balanced q).2
  obtain ⟨rep,fit,σ,pick,all⟩:=common_linear root large (cut x y U V)
    (fun q=>(population q).1) (fun q=>(population q).2)
    (by simpa only [Coordinates,Fintype.card_sum,Fintype.card_fin] using copyRoom)
    (by simpa only [Coordinates,Fintype.card_sum,Fintype.card_fin] using negligible)
  exact ⟨U,V,rep,fit,σ,pick,all⟩

#print axioms population_of_mean
#print axioms owner_coordinates

end
end Paper7.NativePortGrid
