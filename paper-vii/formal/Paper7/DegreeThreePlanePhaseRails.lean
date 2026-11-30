import Paper7.DegreeThreePlanePhaseState

/-! The old rails which are actually cut continue on the entry or
exit in the correct orientation. All untouched wires retain their old
stable slots. The new four rails are the last physical ladder rungs. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase
open PlaneCross PlaneCross.Physical Trace
open scoped Classical
variable {L:Type} {W:Wired L} {ps:List (Wired.Pair L)}
variable (s:Growing.State W ps) (P:Presentation s.net) (p:Wired.Pair L) (xs:List (Fin ps.length))

theorem old_eval (j:Fin ps.length) (r:Fin 4):
    rail (Growing.add s p xs) (next s P p xs) j.succ r=
    traffic P.code.m (P.view.e (a s p)) (P.view.e (b s p)) (seg s xs).length
      (after (allCode P.view) (tracks (a s p) (seg s xs)) (sides (a s p) (seg s xs)) (rail s P j r) (seg s xs).length):=by
  change (next s P p xs).view.e (Growing.nextName s.tracks (R s p xs).extent (R s p xs).beam (j.succ,r))=_
  rw [Growing.nextName,Fin.cases_succ]
  exact path_extent P (a s p) (b s p) (Growing.signals s p).property (seg s xs) (Growing.across_forced s xs)
    (away s p xs _) (away s p xs _) (s.tracks (j,r))

theorem freshRail (r:Fin 4):rail (Growing.add s p xs) (next s P p xs) (0:Fin (ps.length+1)) r=P.code.m+72*xs.length+(rung r).val:=by
  change (next s P p xs).view.e (Growing.nextName s.tracks (R s p xs).extent (R s p xs).beam (0,r))=_
  rw [Growing.nextName,Fin.cases_zero]
  apply (path_beam P (a s p) (b s p) (Growing.signals s p).property (seg s xs)
    (Growing.across_forced s xs) r).trans
  rw [Growing.across_length];omega

theorem oldRailMiss (no:xs.Nodup) (j:Fin ps.length) (r:Fin 4) (miss:j∉xs):
    rail (Growing.add s p xs) (next s P p xs) j.succ r=rail s P j r:=by
  rw [old_eval]
  have absent:∀i<(seg s xs).length,rail s P j r≠(allCode P.view).mark (tracks (a s p) (seg s xs) i):=by
    intro i cap eq
    have names:s.tracks (j,r)=(Frontier.data (seg s xs) (a s p) i).1:=P.view.e_inj eq
    have d:=data_decode s xs (a s p) ⟨i,cap⟩
    rw [d] at names
    have same:=s.tracks.injective names
    have memEq:j=xs[(Four.decode xs (cell s) ⟨i,cap⟩).1]:=congrArg Prod.fst same
    apply miss;rw [memEq];exact List.getElem_mem _
  rw [unchanged (allView P.view) _ _ _ _ (fresh s p xs no) absent]
  apply traffic_old (P.view.e_lt (s.tracks (j,r)))
  · exact fun h=>s.separated _ _ (P.view.e_inj h).symm
  · exact fun h=>s.separated _ _ (P.view.e_inj h).symm

theorem oldRailHit (no:xs.Nodup) (z:Fin xs.length) (r:Fin 4):
    rail (Growing.add s p xs) (next s P p xs) xs[z].succ r=
      P.code.m+4*(4*z.val+r.val)+(if r.val%2=1 then 3 else 0):=by
  rw [old_eval]
  let i:=Four.index xs (cell s) z r
  have sel:=data_index s xs (a s p) z r
  have nm:(allCode P.view).mark (tracks (a s p) (seg s xs) i.val)=rail s P xs[z] r:=by
    change P.view.e ((Frontier.data (seg s xs) (a s p) (4*z.val+r.val)).1)=_
    rw [sel];rfl
  have sd:sides (a s p) (seg s xs) i.val=decide (r.val%2=1):=by
    change (Frontier.data (seg s xs) (a s p) (4*z.val+r.val)).2=_
    rw [sel];exact trueSide r
  have ib:i.val<(seg s xs).length:=i.isLt
  rw [←nm,crossed_tail (allView P.view) _ _ (seg s xs).length i.val ib (fresh s p xs no)]
  change traffic P.code.m _ _ _ (P.code.m+4*i.val+(if sides (a s p) (seg s xs) i.val then 3 else 0))=_
  rw [traffic_split (P.view.e_lt (a s p)) (P.view.e_lt (b s p)) i.val ib,sd]
  simp only [decide_eq_true_eq];rfl
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase.oldRailHit
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Phase.freshRail
