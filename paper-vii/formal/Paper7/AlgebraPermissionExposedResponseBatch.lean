import Paper7.AlgebraPermissionExposedResponseRows

/-! The variable raw native reply stream expands into the existing
interpolation input on the same tape. Its original prefix survives
all searches, rank computations, and frame writes. -/
namespace Paper7.PermissionExposedResponseBatch
open PermissionExposedPairStream PermissionExposedResponseTokens PermissionExposedResponseAtlas PermissionExposedResponseRows
  PermissionBareVacancyLookup PermissionExposedWriting PermissionExposedWriteLoop PermissionExposedFrameBatch
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree Public NativeBinary
open scoped Classical

def table (src b n S r dst cap:Term d):Family d:=.each r
  (row src.up b.up n.up index S.up (pos dst.up (stride S).up index) cap.up)
theorem written (src b n S r dst cap:Term d) (v:Fin d→ℕ) (m state:ℤ→Bool) (xs:ℕ→List Bool)
    (nv:n.eval v=r.eval v*(S.eval v+1)) (fit:∀k<r.eval v,(xs k).length≤S.eval v)
    (raw:Raw (src.eval v) (n.eval v) (tokens xs (r.eval v)) m) (below:src.eval v+2*n.eval v≤b.eval v)
    (atlas:Table (b.eval v) (n.eval v) m (stop_ (tokens xs (r.eval v))))
    (save:agree ((top b n).eval v) state m) (before:(top b n).eval v≤dst.eval v)
    (room:dst.eval v+r.eval v*(2*(S.eval v+1))≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (PermissionExposedRawGrid.blocks (S.eval v) (r.eval v) xs) state
      (rows 0 state ((table src b n S r dst cap).rows v)):=by
  let block:=fun i=>PermissionExposedFrameBytes.bytes (S.eval v) (xs i)
  let T:=top b n;let w:=2*(S.eval v+1)
  have len (i:ℕ):(tape block i).length=i*w:=PermissionExposedRawGrid.length_ .. 
  apply PermissionExposedWriteLoop.printed r _ v state (T.eval v) _ _ block before (by rw [len];exact room)
  intro i guard mem keep
  let u:=extend v i;have lv (c:Term d):c.up.eval u=c.eval v:=Term.lifted ..
  let dest:=pos dst.up (stride S).up (index (k:=d))
  have ix:(index (k:=d)).eval u=i:=index_value ..
  have at_:dest.eval u=dst.eval v+i*w:=by rw [PermissionExposedFrameBatch.position,lv,lv,stride_,ix,Nat.mul_comm]
  have t_:(top b.up n.up).eval u=T.eval v:=by rw [top_at,lv,lv];exact (top_at b n v).symm
  have whole:dst.eval v+(i+1)*w≤cap.eval v:=(Nat.add_le_add_left (Nat.mul_le_mul_right w guard) _).trans room
  have given:=PermissionExposedResponseRows.written src.up b.up n.up (index (k:=d)) S.up dest cap.up u m mem (r.eval v) xs
    (by rw [lv,lv];exact nv) (by rw [index_value];exact guard) (by rw [lv];exact fit)
    (by rw [lv,lv];exact raw) (by rw [lv,lv,lv];exact below) (by rw [lv,lv];exact atlas)
    (by rw [t_];exact fun k hk=>(keep k hk).trans (save k hk)) (by rw [t_,at_];exact before.trans (Nat.le_add_right ..))
    (by rw [at_,lv,lv];rw [Nat.succ_mul,←Nat.add_assoc] at whole;exact whole)
  simpa only [lv,at_,ix,len] using given

def nT (r S:Term d):=r.times (S.plus (.constant 1))
def bT (src n:Term d):=src.plus ((Term.constant 2).times n)
def endT (src n b:Term d):=(top b n).plus src
def sizeT (src n:Term d):=src.plus ((Term.constant 2).times n)
def capT (src n b:Term d):=(top b n).plus (sizeT src n)
def program (src r S:Term d):Family d:=
  let n:=nT r S;let b:=bT src n;let T:=top b n
  .seq (PermissionExposedResponseAtlas.program src n b) (.seq (copyTemplate src (.constant 0) T)
    (table src b n S r (endT src n b) (capT src n b)))

theorem packed (src r S:Term d) (v:Fin d→ℕ) (pre:List Bool) (xs:ℕ→List Bool) (m:ℤ→Bool)
    (length_:src.eval v=pre.length) (prior:view m 0 pre.length=pre)
    (raw:Raw (src.eval v) ((nT r S).eval v) (tokens xs (r.eval v)) m) (fit:∀i<r.eval v,(xs i).length≤S.eval v):
    let n:=nT r S;let b:=bT src n;let T:=top b n;let out:=rows 0 m ((program src r S).rows v)
    view out (T.eval v) (pre++PermissionExposedRawGrid.blocks (S.eval v) (r.eval v) xs).length=
      pre++PermissionExposedRawGrid.blocks (S.eval v) (r.eval v) xs:=by
  let N:=nT r S;let b:=bT src N;let T:=top b N;let dest:=endT src N b;let cap:=capT src N b
  let A:=PermissionExposedResponseAtlas.program src N b;let test:=rows 0 m (A.rows v)
  let M:=rows 0 test ((copyTemplate src (.constant 0) T).rows v);let frames:=PermissionExposedRawGrid.blocks (S.eval v) (r.eval v) xs
  have ne:N.eval v=r.eval v*(S.eval v+1):=Term.times_value ..
  have be:b.eval v=src.eval v+2*N.eval v:=by change src.eval v+((Term.constant 2).times N).eval v=_;rw [Term.times_value];rfl
  have total_:T.eval v=PermissionBareVacancyLookup.finish (b.eval v) (N.eval v):=top_at ..
  have high_:b.eval v≤T.eval v:=by rw [total_];dsimp only [PermissionBareVacancyLookup.finish];omega
  have pv:dest.eval v=T.eval v+pre.length:=by change T.eval v+src.eval v=_;rw [length_]
  have cv:cap.eval v=T.eval v+(src.eval v+2*N.eval v):=by change T.eval v+(src.eval v+((Term.constant 2).times N).eval v)=_;rw [Term.times_value];rfl
  obtain ⟨saved,raw_,ranks⟩:=built src N b v m (tokens xs (r.eval v)) raw be.ge
  have old:view test 0 pre.length=pre:=by
    apply Eq.trans _ prior;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    rw [Nat.zero_add];exact saved _ (by have:=i.isLt;omega)
  have new_:view M (T.eval v) pre.length=pre:=by
    change view (rows 0 test ((copyTemplate src (.constant 0) T).rows v)) _ _=_
    rw [copy_template,length_];exact (copy_value pre.length 0 (T.eval v) test (Or.inl (by omega))).trans old
  have keep:agree (T.eval v) M test:=by
    intro i hi;change rows 0 test ((copyTemplate src (.constant 0) T).rows v) i=_
    rw [copy_template];exact copy_other _ _ _ _ _ (.inl hi)
  have len:frames.length=r.eval v*(2*(S.eval v+1)):=PermissionExposedRawGrid.length_ ..
  have twice:2*N.eval v=r.eval v*(2*(S.eval v+1)):=by rw [ne];ring
  have placed:=written src b N S r dest cap v test M xs ne fit raw_ be.ge ranks keep (pv ▸ Nat.le_add_right ..)
    (by rw [pv,cv,length_,twice];omega)
  let final_:=rows 0 M ((table src b N S r dest cap).rows v)
  have keepPre:view final_ (T.eval v) pre.length=pre:=by
    apply Eq.trans _ new_;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    exact placed.2 _ (by have:=i.isLt;omega) (.inl (pv ▸ Nat.add_lt_add_left i.isLt _))
  dsimp only;rw [program,Family.rows,Family.rows,rows_append,rows_append,List.length_append,view_append,keepPre]
  rw [←pv];exact congrArg (pre++·) placed.1

#print axioms packed
end Paper7.PermissionExposedResponseBatch
