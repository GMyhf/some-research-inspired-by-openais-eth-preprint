import Paper7.AlgebraPermissionExposedResponseLookup
import Paper7.AlgebraPermissionExposedBooleanEmit
import Paper7.AlgebraPermissionExposedFrameWriter
import Paper7.AlgebraPermissionExposedRawGrid

/-! Each observed row is reconstructed from the same immutable stream,
in increasing native bit order. The rank machine supplies every frame
boundary and all occupancy bits. -/
namespace Paper7.PermissionExposedResponseRows
open PermissionExposedPairStream PermissionExposedResponseTokens PermissionExposedResponseAtlas PermissionExposedResponseLookup
  PermissionBareVacancyLookup PermissionBareRecordRelation PermissionExposedWriting PermissionExposedWriteLoop
  PermissionExposedFrameBatch WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree Public
  NativeBinary
open scoped Classical

theorem freeze (p:Rel d) (n:Term d) (v:Fin d→ℕ) (m s:ℤ→Bool) (keep:agree (n.eval v) s m):
    p.holds v s (n.eval v) ↔ p.holds v m (n.eval v):=by
  let z:=p.compile n
  have hs:=p.compiled n v s;have hm:=p.compiled n v m
  exact hs.2.symm.trans ((congrArg (·=true) ((z.tree v).congr_mem s m _ hm.1 keep)).to_iff.trans hm.2)

def cell (src b n j i dst cap:Term d):Family d:=
  PermissionExposedBooleanEmit.two (get false src b n j i) (get true src b n j i) (top b n) dst cap
def row (src b n j S dst cap:Term d):Family d:=
  .each (S.plus (.constant 1)) (cell src.up b.up n.up j.up index (addr dst.up index) cap.up)

theorem byte_ (src b n j i dst cap:Term d) (v:Fin d→ℕ) (m s:ℤ→Bool) (r S:ℕ) (xs:ℕ→List Bool)
    (nv:n.eval v=r*(S+1)) (hi:j.eval v<r) (ci:i.eval v≤S) (fit:∀k<r,(xs k).length≤S)
    (raw:Raw (src.eval v) (n.eval v) (tokens xs r) m) (below:src.eval v+2*n.eval v≤b.eval v)
    (atlas:Table (b.eval v) (n.eval v) m (stop_ (tokens xs r)))
    (save:agree ((top b n).eval v) s m) (before:(top b n).eval v≤dst.eval v) (room:dst.eval v+2≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionExposedFrameBytes.block (xs (j.eval v)) (i.eval v)) s
      (rows 0 s ((cell src b n j i dst cap).rows v)):=by
  let T:=top b n;let t:=i.eval v;let w:=xs (j.eval v)
  have pair_ (a:Bool):(get a src b n j i).holds v s (T.eval v) ↔ t<w.length ∧ (a=false ∨ w[t]?.getD false=true):=
    (freeze _ T v m s save).trans (get_ a src b n j i v m (T.eval v) r S xs nv hi ci fit raw below atlas (top_at .. ▸ le_rfl))
  apply PermissionExposedBooleanEmit.written _ _ _ dst cap v s (decide (t<w.length)) (w[t]?.getD false) before room
  · rw [pair_,decide_eq_true_eq];simp
  · rw [pair_];by_cases live:t<w.length
    · simp only [live,Bool.true_eq_false,false_or,true_and]
    · simp only [live,Bool.true_eq_false,false_or,false_and,List.getElem?_eq_none (by omega:w.length≤t),Option.getD_none,Bool.false_eq_true]

theorem written (src b n j S dst cap:Term d) (v:Fin d→ℕ) (m s:ℤ→Bool) (r:ℕ) (xs:ℕ→List Bool)
    (nv:n.eval v=r*(S.eval v+1)) (hi:j.eval v<r) (fit:∀k<r,(xs k).length≤S.eval v)
    (raw:Raw (src.eval v) (n.eval v) (tokens xs r) m) (below:src.eval v+2*n.eval v≤b.eval v)
    (atlas:Table (b.eval v) (n.eval v) m (stop_ (tokens xs r)))
    (save:agree ((top b n).eval v) s m) (before:(top b n).eval v≤dst.eval v) (room:dst.eval v+2*(S.eval v+1)≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionExposedFrameBytes.bytes (S.eval v) (xs (j.eval v))) s
      (rows 0 s ((row src b n j S dst cap).rows v)):=by
  let T:=top b n;let B:=PermissionExposedFrameBytes.block (xs (j.eval v))
  have len (i:ℕ):(tape B i).length=2*i:=(PermissionCoordinateBlocks.blocks_length _ i 2 (fun _=>rfl)).trans (Nat.mul_comm ..)
  rw [←PermissionExposedFrameWriter.strings]
  apply PermissionExposedWriteLoop.printed (S.plus (.constant 1)) _ v s (T.eval v) _ _ B before
    (by rw [len];exact room)
  intro i guard state keep
  let u:=extend v i;have lv (c:Term d):c.up.eval u=c.eval v:=Term.lifted ..
  have ix:(index (k:=d)).eval u=i:=index_value ..
  have at_:(addr dst.up (index (k:=d))).eval u=dst.eval v+2*i:=by rw [tag_at,index_value,lv]
  have t_:(top b.up n.up).eval u=T.eval v:=by rw [top_at,lv,lv];exact (top_at b n v).symm
  have ci:i≤S.eval v:=Nat.le_of_lt_succ guard
  have given:=byte_ src.up b.up n.up j.up (index (k:=d)) (addr dst.up index) cap.up u m state r (S.eval v) xs
    (by rw [lv];exact nv) (by rw [lv];exact hi) (by rw [index_value];exact ci) fit
    (by rw [lv,lv];exact raw) (by rw [lv,lv,lv];exact below) (by rw [lv,lv];exact atlas)
    (by rw [t_];exact fun k hk=>(keep k hk).trans (save k hk))
    (by rw [t_,at_];exact before.trans (Nat.le_add_right ..)) (by rw [at_,lv];omega)
  simpa only [lv,at_,ix,len] using given

#print axioms written
end Paper7.PermissionExposedResponseRows
