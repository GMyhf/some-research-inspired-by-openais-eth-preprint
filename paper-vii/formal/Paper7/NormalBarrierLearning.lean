import Paper7.NormalBarrierGreedy

/-! Full sparse coefficient recovery from Boolean evaluations over any
additive coefficient group with decidable equality. Each new term is
the coefficient at an inclusion-minimal accepted one set of the
residual. Previously found terms are subtracted at the queried point. -/

namespace Paper7.NormalBarrier
open scoped BigOperators
open CapacityPatternsFinite

variable {V R:Type*} [DecidableEq V] [Fintype V] [AddCommGroup R] [DecidableEq R]

def guarded (T:Finset (Finset V)) (c:Finset V→R) (A:Finset V) := if A∈T then c A else 0

omit [DecidableEq R] in
theorem opposite_eval (T:Finset (Finset V)) (c:Finset V→R) (X:Finset V) :
    anf (guarded T c) X=moment T c Xᶜ := by
  unfold anf guarded moment
  rw [←Finset.sum_filter,←Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext A
  simp [Finset.subset_compl_iff_disjoint_right.symm,and_comm]

omit [DecidableEq R] in
theorem winning_coefficient (T:Finset (Finset V)) (c:Finset V→R) (E:Finset V) (win:Winner (moment T c) ∅ ∅ E) :
    Eᶜ∈T ∧ moment T c E=c Eᶜ := by
  let g := guarded T c
  have proper (X:Finset V) (sub:X⊆Eᶜ) (neq:X≠Eᶜ) : anf g X=0 := by
    by_contra nz
    rw [opposite_eval] at nz
    have le : E⊆Xᶜ := by simpa using (Finset.compl_subset_compl.mpr sub)
    have eq := win.maximal Xᶜ le (by simp) nz
    exact neq (by simpa using congrArg (fun z:Finset V => zᶜ) eq)
  have eval := opposite_eval T c Eᶜ
  simp only [compl_compl] at eval
  rw [anf,←Finset.sum_erase_add _ _ (Finset.mem_powerset_self Eᶜ)] at eval
  have zeros : (∑X∈Eᶜ.powerset.erase Eᶜ,guarded T c X)=0 := by
    apply Finset.sum_eq_zero
    intro X hX
    have pair := Finset.mem_erase.mp hX
    have sub := Finset.mem_powerset.mp pair.2
    apply anf_faithful g X
    intro A ss
    exact proper A (ss.trans sub) (fun eq => pair.1 (Finset.Subset.antisymm sub (eq ▸ ss)))
  rw [zeros,zero_add] at eval
  have mem : Eᶜ∈T := by
    by_contra miss
    have z := win.accepts
    exact z (by simpa [guarded,miss] using eval.symm)
  exact ⟨mem,by simpa [guarded,mem] using eval.symm⟩

def remove (f:Finset V→R) (a:Finset V) (v:R) (D:Finset V) := f D-if Disjoint a D then v else 0

omit [Fintype V] [DecidableEq R] in
theorem remove_eval (T:Finset (Finset V)) (c:Finset V→R) {a:Finset V} (h:a∈T) :
    remove (moment T c) a (c a)=moment (T.erase a) c := by
  funext D
  have eq := Finset.sum_erase_add T (fun x => if Disjoint x D then c x else 0) h
  exact sub_eq_iff_eq_add.mpr eq.symm

noncomputable def recover (t:ℕ) : ℕ→(Finset V→R)→List (Finset V×R)
  | 0,_ => []
  | n+1,f => if test t f ∅ ∅ then
      let E := select t f
      (Eᶜ,f E)::recover t n (remove f Eᶜ (f E)) else []

theorem recover_correct (t fuel:ℕ) (T:Finset (Finset V)) (c:Finset V→R)
    (nonzero:∀A∈T,c A≠0) (cap:T.card≤t) (steps:T.card≤fuel) :
    let out := recover t fuel (moment T c)
    out.length=T.card ∧ out.toFinset=T.image (fun a => (a,c a)) := by
  induction fuel generalizing T with
  | zero =>
    have h : T=∅ := Finset.card_eq_zero.mp (by omega)
    simp [recover,h]
  | succ n ih =>
    rw [recover]
    split
    next yes =>
      obtain ⟨E0,_,_,accept⟩ := (test_correct T c t cap ∅ ∅ (by simp)).mp yes
      let E := select t (moment T c)
      obtain ⟨found,meas⟩ := winning_coefficient T c E (select_correct T c t cap ⟨E0,accept⟩)
      have remaining := Finset.card_erase_of_mem found
      have bound : (T.erase Eᶜ).card≤n := by omega
      have good := ih (T.erase Eᶜ) (fun a ha => nonzero a (Finset.mem_erase.mp ha).2)
        ((Finset.card_le_card (Finset.erase_subset ..)).trans cap) bound
      let rest := (Eᶜ,moment T c E)::recover t n (remove (moment T c) Eᶜ (moment T c E))
      change rest.length=T.card ∧ rest.toFinset=T.image (fun a => (a,c a))
      dsimp only [rest]
      simp only [meas,remove_eval T c found,List.length_cons,List.toFinset_cons,good.1,good.2]
      refine ⟨by have pos := Finset.card_pos.mpr ⟨_,found⟩; omega,?_⟩
      exact (Finset.image_insert (fun a => (a,c a)) Eᶜ (T.erase Eᶜ)).symm.trans
        (congrArg (Finset.image (fun a => (a,c a))) (Finset.insert_erase found))
    next no =>
      have empty : T=∅ := by
        by_contra nz
        obtain ⟨D,_,good⟩ := sparse_radius T c t (Finset.nonempty_iff_ne_empty.mpr nz) nonzero cap
        exact no ((test_correct T c t cap _ _ (by simp)).mpr ⟨D,Finset.empty_subset _,by simp,good⟩)
      simp [empty]

theorem recovered_distinct (t:ℕ) (T:Finset (Finset V)) (c:Finset V→R) (nonzero:∀A∈T,c A≠0) (cap:T.card≤t) :
    (recover t t (moment T c)).Nodup := by
  have ⟨len,table⟩ := recover_correct t t T c nonzero cap cap
  apply Multiset.coe_nodup.mp
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (recover t t (moment T c)).toFinset.card=(recover t t (moment T c)).length
  rw [table,len,Finset.card_image_of_injective]
  exact fun a b eq => congrArg Prod.fst eq

end Paper7.NormalBarrier

#print axioms Paper7.NormalBarrier.winning_coefficient
#print axioms Paper7.NormalBarrier.recover_correct
#print axioms Paper7.NormalBarrier.recovered_distinct
