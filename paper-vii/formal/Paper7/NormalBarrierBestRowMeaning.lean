import Paper7.NormalBarrierBestRowFile
import Paper7.NormalBarrierBucketMeaning
import Paper7.NormalBarrierOwnedRecovery

/-! The maximum-population transducer retains an actual candidate prime
and its actual bucket word. Its chosen row has the full witness count,
so the same chosen modulus separates every promised witness. -/
noncomputable section
set_option maxHeartbeats 100000
namespace Paper7.NormalBarrier.Isolation.BestRowFile
open NativeDfsControl NativeDfsControl.Files OwnedLocals
open scoped BigOperators Classical

theorem ones_size (p : ℕ) (f : ℕ→Bool) :
    (Sampling.File.ones (List.ofFn (fun i:Fin p=>f i.val))).length=
      ∑r∈Finset.range p,if f r then 1 else 0 := by
  unfold Sampling.File.ones
  simp only [List.length_flatMap,List.map_ofFn,List.sum_ofFn,apply_ite,List.length_singleton,List.length_nil]
  exact Fin.sum_univ_eq_sum_range (fun r=>if f r then 1 else 0) p

variable {E S : Type} [Fintype E] [Fintype S] [DecidableEq S] {w : ℕ}
def record (H : Model E S w) (p : ℕ) : Record :=
  ⟨p,List.ofFn (fun r:Fin p=>decide (fold (OwnedIsolation.rootVector H p) p r.val≠0))⟩

theorem score (H : Model E S w) (p : ℕ) : (record H p).score=(OwnedIsolation.observed H p).card := by
  change (Sampling.File.ones (List.ofFn (fun r:Fin p=>decide (fold (OwnedIsolation.rootVector H p) p r.val≠0)))).length=_
  rw [ones_size p (fun r=>decide (fold (OwnedIsolation.rootVector H p) p r≠0))]
  simp only [OwnedIsolation.observed,Finset.card_filter,decide_eq_true_eq]

theorem row (H : Model E S w) (p : ℕ) (pos : 0<p) :
    (record H p).bits=(BucketFile.original (OwnedIsolation.rootVector H p) p pos).row := by
  apply congrArg List.ofFn
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact (BucketFile.true_iff _).symm.trans (by rw [BucketFile.folding]) |>.symm

def winning (H : Model E S w) (t : ℕ) :=
  best (record H 2) ((candidates w t).map (record H))

theorem candidate_allowed {p : ℕ} (w t : ℕ) (member : p∈2::candidates w t) :
    0<p ∧ p≤cap (w*t.choose 2+1) := by
  rcases List.mem_cons.mp member with rfl|cand
  · constructor
    · decide
    · unfold cap;nlinarith [Nat.one_le_pow 2 (w*t.choose 2+1+2) (by omega)]
  · have hp:=Finset.mem_filter.mp ((mem_candidates w t p).mp cand)
    exact ⟨hp.2.pos,Nat.le_of_lt_succ (Finset.mem_range.mp hp.1)⟩

theorem winning_ok (H : Model E S w) (W : Finset (Witness w)) (t : ℕ) (size : W.card≤t)
    (odd : ∀A∈W,Odd (extensions H A).card) (no : ∀A∉W,(extensions H A).card=0) :
    let out:=winning H t
    0<out.p ∧ out.p≤cap (w*t.choose 2+1) ∧ out=record H out.p ∧ out.score=W.card ∧
      Set.InjOn (fun A:Witness w=>code A%out.p) (W:Set _) := by
  have all_:=best_ok (record H 2) ((candidates w t).map (record H))
  have member : ∃p∈2::candidates w t,winning H t=record H p := by
    rcases List.mem_cons.mp all_.1 with eq_|hm
    · exact ⟨2,List.mem_cons_self,eq_⟩
    · obtain ⟨p,hp,eq_⟩:=List.mem_map.mp hm
      exact ⟨p,List.mem_cons_of_mem _ hp,eq_.symm⟩
  obtain ⟨p,hp,chosen⟩:=member
  have pp:(winning H t).p=p:=congrArg Record.p chosen
  obtain ⟨pos,small⟩:=candidate_allowed w t hp
  obtain ⟨q,hq,full⟩:=some_exact W t size
  have qp:0<q:=(Finset.mem_filter.mp hq).2.pos
  have best_: (record H q).score≤(winning H t).score:=all_.2 _
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q,(mem_candidates w t q).mpr hq,rfl⟩))
  rw [score,OwnedIsolation.observed_eq H W odd no qp,full] at best_
  have actual:(winning H t).score=(oddSet W p).card:=by
    rw [chosen,score,OwnedIsolation.observed_eq H W odd no pos]
  have exact_: (winning H t).score=W.card:=Nat.le_antisymm
    (actual.le.trans (odd_card_le W p)) best_
  have inj:=injective_of_exact W p (actual.symm.trans exact_)
  refine ⟨pp ▸ pos,pp ▸ small,?_,exact_,?_⟩
  · rw [pp];exact chosen
  · rw [pp];exact inj

end Paper7.NormalBarrier.Isolation.BestRowFile
#print axioms Paper7.NormalBarrier.Isolation.BestRowFile.winning_ok
