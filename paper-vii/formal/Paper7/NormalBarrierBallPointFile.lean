import Paper7.NormalBarrierLowWeightRound

namespace Paper7.NormalBarrier.LowWeight.Point
open Physical CircuitEncoding NativeBinary PermissionBareRecordRelation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Public Interpreter Flat
attribute [local instance] Classical.propDecidable

def codeAt (H:Term k):=H.plus (.constant 2)
def inputAt (S H:Term k):=(codeAt H).plus S
def outAt (S W H:Term k):=(inputAt S H).plus W
def evaluate (S W H:Term k) (p:Rel (k+1)):Family k:=
  .seq (copyTemplate S (.constant 2) (codeAt H))
    (.seq (NativeGraphCounter.fill W (inputAt S H) H p)
      (Family.Window.place (consult ((.var 0:Term 1))) (fun _=>S.plus W) H))

theorem observed (S W H:Term k) (p:Rel (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (C:Circuit (Fin w)) (ys:List Bool)
    (size_:S.eval v=(sourceFile C).length) (width_:W.eval v=w) (len:ys.length=w)
    (room:2+S.eval v≤H.eval v) (src:CodeReady C m)
    (point:∀i<w,p.holds (extend v i) m (H.eval v) ↔ bit ys i=true):
    let out:=rows 0 m ((evaluate S W H p).rows v)
    out ((outAt S W H).eval v)=C.eval (inputs w ys) ∧ agree (H.eval v) out m:=by
  let s:=S.eval v;let h:=H.eval v;let x:=h+2;let y:=x+s
  let copy:=rows 0 m ((copyTemplate S (.constant 2) (codeAt H)).rows v)
  let built:=rows 0 copy ((NativeGraphCounter.fill W (inputAt S H) H p).rows v)
  have c:x=(codeAt H).eval v:=rfl
  have yf:y=(inputAt S H).eval v:=rfl
  have xt:x=h+2:=rfl
  have power:2+s≤h:=room
  have old (i:ℕ) (hi:i<h):copy i=m i:=by
    change rows 0 m ((copyTemplate S (.constant 2) (codeAt H)).rows v) i=m i
    rw [copy_template];exact copy_other s 2 x i m (Or.inl (by omega))
  have read:∀i<s,copy (x+i:ℕ)=bit (sourceFile C) i:=by
    have view_:view copy x s=view m 2 s:=by
      dsimp only [copy];rw [copy_template];exact copy_value s 2 x m (Or.inl (by omega))
    simp only [view_ofFn,List.ofFn_inj] at view_
    intro i hi;exact (congrFun view_ ⟨i,hi⟩).trans (src i (size_ ▸ hi))
  have safe:h≤y:=by change h≤h+2+s;omega
  obtain ⟨previous,data⟩:=NativeGraphCounter.filled W (inputAt S H) H p v copy safe
  have stable (i:ℕ):p.holds (extend v i) copy h ↔ p.holds (extend v i) m h:=by
    let q:=p.compile H.up
    have a:=(p.compiled H.up (extend v i) copy);have b:=(p.compiled H.up (extend v i) m)
    simp only [Term.lifted] at a b
    have eq:q.value (extend v i) copy=q.value (extend v i) m:=(q.tree _).congr_mem copy m h a.1 old
    exact a.2.symm.trans ((congrArg (·=true) eq).to_iff.trans b.2)
  let r:ℤ→Bool:=fun j=>built ((h:ℤ)+j)
  have address (i:ℕ):r i=built (h+i:ℕ):=by simp [r]
  have load (i:ℕ) (hi:i<(sourceFile C).length):r (2+i:ℕ)=bit (sourceFile C) i:=by
    rw [address,show h+(2+i)=x+i by omega]
    exact (previous _ (by change x+i<y;change x+i<x+s;omega)).trans (read i (by omega))
  have scan (i:ℕ) (hi:i<w):r (2+(sourceFile C).length+i:ℕ)=bit ys i:=by
    rw [address,show h+(2+(sourceFile C).length+i)=y+i by change _=h+2+s+i;omega]
    apply (data _ (width_ ▸ hi)).trans;apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];exact (stable i).trans (point i hi)
  let args:Fin 1→Term k:=fun _=>S.plus W
  let u:=Family.Window.args args v
  have n:(Term.var 0:Term 1).eval u=(sourceFile C).length+w:=by change S.eval v+W.eval v=_;rw [size_,width_]
  obtain ⟨verdict,_⟩:=checked (.var 0) u r C ys len n load scan
  have work:=Family.Window.run_exact (consult (.var 0:Term 1)) args H v built r (fun i=>(address i).symm)
  simp only [evaluate,Family.rows,rows_append]
  refine ⟨?_,fun i hi=>(work.2 i hi).trans ((previous _ (hi.trans_le safe)).trans (old i hi))⟩
  have out: (outAt S W H).eval v=h+(2+(Term.var 0:Term 1).eval u):=by change (h+2+s)+W.eval v=h+(2+(s+W.eval v));omega
  rw [out];exact (work.1 _).trans verdict

end Paper7.NormalBarrier.LowWeight.Point
#print axioms Paper7.NormalBarrier.LowWeight.Point.observed

