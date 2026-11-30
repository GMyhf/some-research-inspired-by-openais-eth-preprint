import Paper7.NormalBarrierBestRowMeaning

/-! The retained first-pass row has a positive, bounded actual prime
even before the relation's sparsity promise is invoked. -/
noncomputable section
namespace Paper7.NormalBarrier.Isolation.BestRowFile
open OwnedLocals
open scoped Classical
variable {E S : Type} [Fintype E] [Fintype S] [DecidableEq S] {w : ℕ}

theorem winning_origin (H : Model E S w) (t : ℕ) :
    (winning H t).p∈2::candidates w t ∧ winning H t=record H (winning H t).p := by
  have member:∃p∈2::candidates w t,winning H t=record H p:=by
    have all_:=best_ok (record H 2) ((candidates w t).map (record H))
    rcases List.mem_cons.mp all_.1 with eq_|hm
    · exact ⟨2,List.mem_cons_self,eq_⟩
    · obtain ⟨p,hp,eq_⟩:=List.mem_map.mp hm
      exact ⟨p,List.mem_cons_of_mem _ hp,eq_.symm⟩
  obtain ⟨p,hp,eq_⟩:=member
  have val_:(winning H t).p=p:=congrArg Record.p eq_
  exact ⟨val_ ▸ hp,by rw [val_];exact eq_⟩

theorem winning_positive (H : Model E S w) (t : ℕ) : 0<(winning H t).p :=
  (candidate_allowed w t (winning_origin H t).1).1

end Paper7.NormalBarrier.Isolation.BestRowFile
#print axioms Paper7.NormalBarrier.Isolation.BestRowFile.winning_origin
