import Paper7.NativeDfsFileCallSpace
import Paper7.CircuitLanguageDecoderTape

namespace Paper7.NativeDfsControl.FileCall
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

theorem same_stops (M:Machine q k B) (C:Config q k B) (s t:ℕ)
    (a:M.table[code (read (run M C s))]=none) (b:M.table[code (read (run M C t))]=none):
    run M C s=run M C t:=by
  rcases le_total s t with leq|leq
  · exact ((congrArg (run M C) (show t=s+(t-s) by omega)).trans
      ((Sequential.run_add M C s (t-s)).trans (Sequential.halted_run M _ a _))).symm
  · exact (congrArg (run M C) (show s=t+(s-t) by omega)).trans
      ((Sequential.run_add M C t (s-t)).trans (Sequential.halted_run M _ b _))

theorem forever (M:Machine q k B) (C:Config q k B) (t u W:ℕ) (halt:M.table[code (read (run M C t))]=none)
    (space:Contained M C t W):Contained M C u W:=by
  intro j _ i;by_cases inside:j≤t
  · exact space j inside i
  · rw [show j=t+(j-t) by omega,Sequential.run_add,Sequential.halted_run M _ halt];exact space t le_rfl i

def Ended (M:Machine q k B) (C:Config q k B):Prop:=M.table[code (read C)]=none

theorem mount_end (Q:Placement.Layout k K) (P:Placement.Layout B A) (M:Machine q k B)
    (S:Config q K A) (T:Config q k B) (id_:Placement.restrict Q P S=T) (stop:Ended M T):
    Ended (Placement.machine Q P M) S:=(Placement.stopped_exact Q P M S).mpr (id_.symm ▸ stop)

theorem after_end (L:Machine q k B) (R:Machine r k B) (b:Fin r→Bool)
    (a:Fin q→Bool) (S:Config r k B) (T:Config (q+r+1) k B) (id_:T=Sequential.rightState a S) (stop:Ended R S):
    Ended (Sequential.machine L R b) T:=id_.symm ▸ (Sequential.right_stopped L R b a S).mpr stop

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem pair_bound (D:Decider) (a b:Fin D.k) (diff:a≠b) (x q y:Input) (t W:ℕ)
    (ready:D.stopped (run D.machine (D.initial x) t)) (space:Contained D.machine (D.initial x) t W)
    (ha:(run D.machine (D.initial x) t).head a=0) (ta:(run D.machine (D.initial x) t).tape a=RawWriter.sourceCell q)
    (hb:(run D.machine (D.initial x) t).head b=0) (tb:(run D.machine (D.initial x) t).tape b=RawWriter.sourceCell y):
    let Z:=PairMedia.joined D a b diff;let cost:=PairMedia.fee q.1 y.1
    ∀u,Contained Z.machine (Z.initial x) u (W+cost):=by
  let E:=extended D 1;let Q:=PairMedia.layout a b diff
  let R:=Placement.machine Q (.refl 2) PairMedia.machine
  let C:=run E.machine (E.initial x) t;let S:=Sequential.transfer (PairMedia.glyph 0) C
  let c:=PairMedia.fee q.1 y.1
  have src:Placement.restrict (leftLayout D.k 1) (.refl 2) (E.initial x)=D.initial x:=extended_start .. 
  have norm:Placement.restrict (leftLayout D.k 1) (.refl 2) C=run D.machine (D.initial x) t:=
    (Placement.run_exact ..).trans (congrArg (fun z=>run D.machine z t) src)
  have ls:E.stopped C:=(Placement.stopped_exact _ _ _ _).mpr (norm.symm ▸ ready)
  have lspan:Contained E.machine (E.initial x) t W:=by
    have sh:=placed_space (leftLayout D.k 1) (.refl 2) D.machine (E.initial x) t 0 W (fun _=>⟨le_rfl,le_rfl⟩) (src.symm ▸ space)
    simpa only [Nat.zero_add] using sh
  have starting:Placement.restrict Q (.refl 2) S=PairMedia.start (Fields.bits q) (Fields.bits y):=PairMedia.entry D a b diff x q y t ha ta hb tb
  obtain ⟨result,stop⟩:=PairMedia.complete (Fields.bits q) (Fields.bits y)
  simp only [Fields.bits,List.length_ofFn] at result
  have seen:Placement.restrict Q (.refl 2) (run R S c)=PairMedia.finish (Fields.bits q) (Fields.bits y):=
    (Placement.run_exact ..).trans ((congrArg (fun z=>run PairMedia.machine z c) starting).trans result)
  have rh:Ended R (run R S c):=mount_end Q (.refl 2) PairMedia.machine _ _ seen stop
  have inner:Contained R S c (W+c):=by
    intro j hj i;have h:=reach R S j i;have init:=lspan t le_rfl i
    change -(W:ℤ)≤S.head i ∧ S.head i≤(W:ℤ) at init
    exact ⟨by omega,by omega⟩
  obtain ⟨u,_,used,finish⟩:=sequential_space E.machine R (PairMedia.glyph 0) (fun _=>false) (E.initial x) t c W (W+c) lspan ls inner
  let Z:=PairMedia.joined D a b diff
  let end_:=run Z.machine (Z.initial x) u
  have atEnd:end_=Sequential.rightState C.register (run R S c):=finish
  have stopped:Z.stopped end_:=after_end E.machine R (PairMedia.glyph 0) C.register _ end_ atEnd rh
  rw [max_eq_right (Nat.le_add_right W c)] at used
  exact fun j=>forever Z.machine (Z.initial x) u j (W+c) stopped used

end Paper7.NativeDfsControl.FileCall
#print axioms Paper7.NativeDfsControl.FileCall.pair_bound
