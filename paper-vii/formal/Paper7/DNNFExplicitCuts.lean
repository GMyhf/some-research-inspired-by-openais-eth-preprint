import Paper7.DNNFExplicitGraph
import Paper7.DNNFExplicitIndicator
import Paper7.DNNFExplicitGap

namespace Paper7.DNNF.Explicit
open scoped BigOperators
open Complex
variable {V : Type} [Fintype V] [DecidableEq V]

theorem edge_energy (G : Graph V) (S : Finset V) (move : V→V)
    (edge : ∀v,move v≠v→move v∈G.adj v) :
    (∑v,normSq (centeredSignal S v-centeredSignal S (move v)))≤2*((G.cross S).card:ℝ) := by
  let A:=Finset.univ.filter (fun v=>v∈S ∧ move v∉S)
  let B:=Finset.univ.filter (fun v=>v∉S ∧ move v∈S)
  have a:A.card≤(G.cross S).card:=by
    apply Finset.card_le_card_of_injOn (fun v=>(v,move v))
    · intro v mem
      obtain ⟨inside,outside⟩:=(Finset.mem_filter.mp mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside,outside,edge v (fun eq=>outside (eq.symm ▸ inside))⟩
    · intro u _ v _ eq
      exact congrArg Prod.fst eq
  have b:B.card≤(G.cross S).card:=by
    apply Finset.card_le_card_of_injOn (fun v=>(move v,v))
    · intro v mem
      obtain ⟨outside,inside⟩:=(Finset.mem_filter.mp mem).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside,outside,
        G.symm (edge v (fun eq=>outside (eq ▸ inside)))⟩
    · intro u _ v _ eq
      exact congrArg Prod.snd eq
  have sum:(∑v,normSq (centeredSignal S v-centeredSignal S (move v)))=(A.card:ℝ)+(B.card:ℝ):=by
    simp only [signal_difference,Finset.sum_add_distrib,Finset.sum_boole,A,B]
  rw [sum]
  exact_mod_cast (show A.card+B.card≤2*(G.cross S).card by omega)

variable {N : ℕ} [NeZero N]

theorem shear_cut (S : Finset (Square N)) (j : Fin 4) (b : Bool) :
    shearEnergy (centeredSignal S) j b≤2*(((graph N).cross S).card:ℝ) := by
  exact edge_energy (graph N) S (outwardM j b)
    (fun v ne=>generator_edge N (.inl (j,b)) v ne)

theorem shift_cut (S : Finset (Square N)) (b : Bool) :
    shiftEnergy (centeredSignal S) b≤2*(((graph N).cross S).card:ℝ) := by
  exact edge_energy (graph N) S (shift b)
    (fun v ne=>generator_edge N (.inr b) v ne)

theorem generator_cuts (S : Finset (Square N)) :
    shearTotal (centeredSignal S)+(shiftEnergy (centeredSignal S) true+shiftEnergy (centeredSignal S) false)≤
      20*(((graph N).cross S).card:ℝ) := by
  have shear:shearTotal (centeredSignal S)≤16*(((graph N).cross S).card:ℝ):=by
    have h:=Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4)))
      (fun j _=>add_le_add (shear_cut S j false) (shear_cut S j true))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change shearTotal (centeredSignal S)≤_ at h
    norm_num at h
    nlinarith
  have left:=shift_cut S true
  have right:=shift_cut S false
  linarith

theorem graph_expands (S : Finset (Square N)) (balanced : Balanced (Fintype.card (Square N)) S) :
    Fintype.card (Square N)≤540*((graph N).cross S).card := by
  have m:=balanced_signal S balanced
  have gap:=spectral_gap (centeredSignal S) (signal_mean S)
  have cost:=generator_cuts S
  have result:(Fintype.card (Square N):ℝ)≤540*(((graph N).cross S).card:ℝ):=by
    change 2*(Fintype.card (Square N):ℝ)≤9*energy (centeredSignal S) at m
    linarith
  exact_mod_cast result

theorem explicit_expander (N : ℕ) [NeZero N] :
    (∀v,((graph N).adj v).card≤20) ∧
      ∀S,Balanced (Fintype.card (Square N)) S→
        Fintype.card (Square N)≤540*((graph N).cross S).card :=
  ⟨graph_degree N,fun S h=>graph_expands S h⟩

#print axioms graph_expands
#print axioms explicit_expander
end Paper7.DNNF.Explicit
