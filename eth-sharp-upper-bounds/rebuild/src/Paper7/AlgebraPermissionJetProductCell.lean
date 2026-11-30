import Paper7.AlgebraPermissionCoordinateMachine
import Paper7.AlgebraPermissionCompanionScatter
import Paper7.AlgebraPermissionWordOutputs

/-! A selected product word in a larger actual memory. All operands
come from existing data windows; the resulting word is copied into
the next reserved output slot before the scratch is reused. -/
namespace Paper7.PermissionJetProductCell
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionCoordinateGrid
  PermissionCoordinateSweep PermissionCoordinateBlocks PermissionCoordinateMachine
def slot (w base e r k:ℕ):=base+w*(r*e+k)
def coeffAt (w t e i j k:ℕ):=t+w*((i*e+j)*e+k)
def scratch (w d ell e:ℕ):=d+w*(ell*e)
def sources (w e a b t q k:ℕ) (u:Key):Three ℕ:=(slot w a e u.1 u.2.1,slot w b e (q-u.1) u.2.2,coeffAt w t e u.2.1 u.2.2 k)
def cellCode (w ell e a b t d q k:ℕ):List Row:=
  let s:=scratch w d ell e
  PermissionCoordinateBlocks.program w s (sources w e a b t q k) (grid e q)++
  copyRows w (spot w s ((q+1)*(e*e))) (slot w d e q k)

def holds {w:ℕ} (m:ℤ→Bool) (ell e a:ℕ) (x:ℕ→ℕ→Word w):Prop:=
  ∀r i,r<ell → i<e → view m (slot w a e r i) w=encode w (x r i)
def tableHolds {w:ℕ} (m:ℤ→Bool) (e t:ℕ) (c:ℕ→ℕ→ℕ→Word w):Prop:=
  ∀i j k,i<e → j<e → k<e → view m (coeffAt w t e i j k) w=encode w (c i j k)
def fits (w ell e a b t d:ℕ):Prop:=a+w*(ell*e)≤d ∧ b+w*(ell*e)≤d ∧ t+w*(e*e*e)≤d
theorem after (w a x lim:ℕ) (hx:x<lim):a+w*x+w≤a+w*lim:=by
  have h:=Nat.mul_le_mul_left w hx;rw [Nat.mul_succ] at h;omega

theorem cell (w ell e a b t d q k:ℕ) (m:ℤ→Bool) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w)
    (hq:q<ell) (hk:k<e) (fit:fits w ell e a b t d) (ax:holds m ell e a x) (by_:holds m ell e b y) (tc:tableHolds m e t c):
    let out:=rows 0 m (cellCode w ell e a b t d q k)
    (∀j:ℕ,j<slot w d e q k → out j=m j) ∧ view out (slot w d e q k) w=encode w (value e q k x y c):=by
  let s:=scratch w d ell e
  let f:=sources w e a b t q k
  let loc:=slot w d e q k
  let high:=spot w s ((q+1)*(e*e))
  let m0:=rows 0 m (PermissionCoordinateBlocks.program w s f (grid e q))
  have top:d≤s:=Nat.le_add_right _ _
  have inside:loc+w≤s:=after w d _ _ (address_lt _ _ _ _ hq hk)
  have sep:loc+w≤high:=inside.trans (Nat.le_add_right _ _)
  have data:∀u∈grid e q,ready m s f (work q k x y c) u:=by
    intro u hu;obtain ⟨r,i,j⟩:=PermissionCoordinateGrid.bounds hu
    have low: q-u.1<ell:=(Nat.sub_le _ _).trans_lt hq
    exact ⟨(after w a _ _ (address_lt _ _ _ _ (r.trans_lt hq) i)).trans (fit.1.trans top),
      (after w b _ _ (address_lt _ _ _ _ low j)).trans (fit.2.1.trans top),
      (after w t _ _ (address_lt _ _ _ _ (address_lt _ _ _ _ i j) hk)).trans (fit.2.2.trans top),
      ax _ _ (r.trans_lt hq) i,by_ _ _ low j,tc _ _ _ i j hk⟩
  obtain ⟨saved,done_⟩:=PermissionCoordinateBlocks.evaluate w s m f _ _ data
  rw [grid_len,eval_sum] at done_
  dsimp only;simp only [cellCode,rows_append]
  exact ⟨fun j hj=>(copy_other w high loc j m0 (.inl hj)).trans (saved j (by change j<loc at hj;omega)),
    (copy_value w high loc m0 (.inr sep)).trans done_⟩

theorem keep {w ell e a d:ℕ} (x:ℕ→ℕ→Word w) (m b:ℤ→Bool) (old:∀j:ℕ,j<d → b j=m j)
    (end_:a+w*(ell*e)≤d) (raw:holds m ell e a x):holds b ell e a x:=by
  intro r i hr hi;exact (below_view m b d _ w old ((after w a _ _ (address_lt _ _ _ _ hr hi)).trans end_)).trans (raw r i hr hi)

theorem table_keep {w e a d:ℕ} (c:ℕ→ℕ→ℕ→Word w) (m b:ℤ→Bool) (old:∀j:ℕ,j<d → b j=m j)
    (end_:a+w*(e*e*e)≤d) (raw:tableHolds m e a c):tableHolds b e a c:=by
  intro i j k hi hj hk
  exact (below_view m b d _ w old ((after w a _ _ (address_lt _ _ _ _ (address_lt _ _ _ _ hi hj) hk)).trans end_)).trans (raw i j k hi hj hk)

#print axioms cell
#print axioms keep
end Paper7.PermissionJetProductCell
