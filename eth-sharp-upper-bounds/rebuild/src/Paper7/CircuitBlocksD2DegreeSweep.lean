import Paper7.CircuitBlocksD2ActualDegrees
import Paper7.NativeGraphOriginalSource

noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
open NativeGraphCounter NativeGraphTrial NativePhysicalSlots.File NativeDfsNetwork.BareGraph NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open PermissionBareRecordRelation PermissionExposedPublicPowers
attribute [local instance] Classical.propDecidable
def below (x y:Term k):Rel k:=.pure_ (.eq ((x.plus (.constant 1)).minus y) (.constant 0))
theorem below_iff (x y:Term k) (v:Fin k→ℕ) (m:ℤ→Bool) (H:ℕ):
    (below x y).holds v m H ↔ x.eval v<y.eval v:=by change x.eval v+1-y.eval v=0 ↔ _;omega
def occurrence (base lim V vw cw edge key:Term k):Rel k:=
  let isLeft:=below key V
  .or (.and isLeft (readsID false base lim (.constant 0) vw cw edge key))
      (.and (.not isLeft) (readsID true base lim (.constant 0) vw cw edge (key.minus V)))
def score (g:Data) (i:ℕ):=if i<g.V then freq g.x i else freq g.y (i-g.V)
theorem score_bound (g:Data) (i:ℕ):score g i≤g.E:=by unfold score;split <;>exact freq_le ..
theorem hit (g:Data) (j:ℕ):j+1<degree g ↔ ∃i<g.V+g.H,j+1<score g i:=by
  rw [reaches];constructor
  · rintro (⟨i,yes⟩|⟨i,yes⟩)
    · exact ⟨i.val,by have:=i.isLt;omega,by rw [score,if_pos i.isLt];exact yes⟩
    · exact ⟨g.V+i.val,by have:=i.isLt;omega,by rw [score,if_neg (by omega),Nat.add_sub_cancel_left];exact yes⟩
  · rintro ⟨i,hi,yes⟩;by_cases left:i<g.V
    · exact Or.inl ⟨⟨i,left⟩,by simpa only [score,if_pos left] using yes⟩
    · exact Or.inr ⟨⟨i-g.V,by omega⟩,by simpa only [score,if_neg left] using yes⟩
def E:Term 7:=.var 0
def V:Term 7:=.var 1
def H:Term 7:=.var 2
def VW:Term 7:=.var 4
def CW:Term 7:=.var 5
def U:Term 7:=NativeGraphMeasure.limit.up.up.up
def firstTable:=top U U
def keys:=V.plus H
def endTable:=block firstTable E keys
def obs:Rel 9:=occurrence U.up.up U.up.up V.up.up VW.up.up CW.up.up index index.up
def sweepAll:Family 7:=.seq (family U U) (NativeGraphCounter.sweep keys E firstTable firstTable obs)
def boot (g:Data):=memory g.raw
theorem measures (g:Data):let v:=dims g
    E.eval v=g.E ∧ V.eval v=g.V ∧ H.eval v=g.H ∧ VW.eval v=g.V.size ∧ CW.eval v=g.H.size ∧
      U.eval v=NativeGraphMeasure.sum_ g.E g.V g.H 0:=by
  have vals:=NativeGraphMeasure.vals (dims g) rfl
  exact ⟨vals.1,vals.2.1,vals.2.2.1,vals.2.2.2.2.1,vals.2.2.2.2.2.1,by
    change NativeGraphMeasure.limit.up.up.up.eval (extend (extend (extend (NativeGraphMeasure.values g.E g.V g.H 0) _) _) _)=_
    rw [Term.lifted,Term.lifted,Term.lifted];exact NativeGraphMeasure.budget_ ..⟩
set_option maxHeartbeats 1000000 in
theorem swept (g:Data):let v:=dims g;let z:=rows 0 (boot g) (sweepAll.rows v)
    NativeGraphCounter.Table (firstTable.eval v) g.E (g.V+g.H) (score g) z:=by
  let v:=dims g;let B:=firstTable.eval v;let L:=U.eval v;let m:=rows 0 (boot g) ((family U U).rows v)
  obtain ⟨e,w,h,vw,cw,ub⟩:=measures g
  have keys_:keys.eval v=g.V+g.H:=by change V.eval v+H.eval v=_;rw [w,h]
  obtain ⟨grid,keep⟩:=power_grid U U v (boot g)
  have widths:g.V.size≤g.V ∧ g.H.size≤g.H:=⟨Nat.size_le.mpr Nat.lt_two_pow_self,Nat.size_le.mpr Nat.lt_two_pow_self⟩
  have fit:g.raw.length≤L:=by
    change (rawEdges g.x g.y g.Y g.X).length≤U.eval v;rw [raw_size,ub]
    have p:=Nat.mul_le_mul_left g.E (show g.V.size+g.H.size+2≤g.V+g.H+2 by omega);unfold NativeGraphMeasure.sum_;omega
  have hi:L≤B:=by change L≤L+_;omega
  have bounds:max (max g.V g.H) (max g.V.size g.H.size)≤L:=by change _≤U.eval v;rw [ub];unfold NativeGraphMeasure.sum_;omega
  have raw:view m 0 g.raw.length=g.raw:=(view_congr m (boot g) 0 g.raw.length (fun j hj=>by simpa only [Nat.zero_add] using keep j (hj.trans_le fit))).trans (memory_view _)
  have actual:=NativeGraphCounter.swept keys E firstTable firstTable obs v m le_rfl
  have lookup (c:ℕ) (hc:c<g.V+g.H):
      PermissionExposedCompactRank.rank (observes obs v m B c) g.E=score g c:=by
    by_cases left:c<g.V
    · rw [score,if_pos left];apply rank_freq;intro i
      let u:=extend (extend v c) i.val
      have read:=bare_id false U.up.up U.up.up (.constant 0) VW.up.up CW.up.up index index.up u m B
        g.x g.y g.Y g.X i (by simpa only [u,Term.lifted] using grid)
        (by simpa only [u,Term.lifted] using And.intro vw cw) (index_value ..)
        (by simpa only [u,Term.lifted,index_value,Bool.false_eq_true,if_false] using left)
        (by simpa only [u,Term.lifted] using bounds) (by change 0+g.raw.length≤B;omega) raw
      have ix:index.up.eval u=c:=by simp only [u,Term.lifted,index_value]
      have kt:V.up.up.eval u=g.V:=by simpa only [u,Term.lifted] using w
      apply Bool.eq_iff_iff.mpr
      change decide ((occurrence U.up.up U.up.up V.up.up VW.up.up CW.up.up index index.up).holds u m B)=true ↔ _
      simp only [decide_eq_true_eq,occurrence,Rel.holds,below_iff,ix,kt,left,true_and,not_true_eq_false,false_and,
        or_false,read,Bool.false_eq_true,if_false,original_id];exact eq_comm
    · rw [score,if_neg left];apply rank_freq;intro i
      let u:=extend (extend v c) i.val;let key:Term 9:=index.up.minus V.up.up
      have ix:index.up.eval u=c:=by simp only [u,Term.lifted,index_value]
      have kt:V.up.up.eval u=g.V:=by simpa only [u,Term.lifted] using w
      have kv:key.eval u=c-g.V:=by change index.up.eval u-V.up.up.eval u=_;rw [ix,kt]
      have read:=bare_id true U.up.up U.up.up (.constant 0) VW.up.up CW.up.up index key u m B
        g.x g.y g.Y g.X i (by simpa only [u,Term.lifted] using grid)
        (by simpa only [u,Term.lifted] using And.intro vw cw) (index_value ..)
        (by change key.eval u<g.H;rw [kv];omega)
        (by simpa only [u,Term.lifted] using bounds) (by change 0+g.raw.length≤B;omega) raw
      apply Bool.eq_iff_iff.mpr
      change decide ((occurrence U.up.up U.up.up V.up.up VW.up.up CW.up.up index index.up).holds u m B)=true ↔ _
      simp only [decide_eq_true_eq,occurrence,Rel.holds,below_iff,ix,kt,left,false_and,not_false_eq_true,true_and,
        false_or]
      apply read.trans;simp only [if_true,original_id,kv];exact eq_comm
  simp only [sweepAll,Family.rows,rows_append]
  intro c hc j hj;have row:=actual.2 c (keys_ ▸ hc) j (e ▸ hj)
  rw [e] at row
  change _=decide (j=PermissionExposedCompactRank.rank (observes obs v m B c) g.E) at row
  rw [lookup c hc] at row;exact row

end Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph
#print axioms Paper7.CircuitBlocks.Boundary.Monomial.SourceGraph.swept
