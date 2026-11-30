import Paper7.AlgebraPermissionExposedReplySlice
import Paper7.AlgebraPermissionExposedSentinel
import Paper7.NativeBinaryCopy

/-! Relocate an arbitrary returned word to the front of the true working
tape. Both its unary end field and all its unaltered data bits are
created physically, even if its old location overlaps the new file. -/
namespace Paper7.PermissionExposedAnswerPrefix
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  PermissionExposedWriting PermissionExposedReplySlice

def saveAt (src w:Term d):=((src.plus w).plus (w.plus w)).plus (.constant 1)
def program (src w:Term d):Family d:=
  let tmp:=saveAt src w
  .seq (copyTemplate w src tmp) (.seq (repeat_ w (.constant 0) true)
    (.seq (single w w (fun _=>false)) (copyTemplate w tmp (w.plus (.constant 1)))))

theorem computed (src w:Term d) (v:Fin d→ℕ) (m:ℤ→Bool):
    let out:=rows 0 m ((program src w).rows v)
    Head out 0 (w.eval v) ∧ view out (w.eval v+1) (w.eval v)=view m (src.eval v) (w.eval v):=by
  let a:=src.eval v;let n:=w.eval v;let b:=(saveAt src w).eval v;let cap:=b+n
  let c:=rows 0 m (copyRows n a b)
  let t:=rows 0 c ((repeat_ w (.constant 0) true).rows v)
  let s:=rows 0 t ((single w w (fun _=>false)).rows v)
  let q:=rows 0 s (copyRows n b (n+1))
  have cb:b=a+n+(n+n)+1:=rfl
  have saved:view c b n=view m a n:=copy_value n a b m (.inl (by omega))
  have write_:=repeated w (.constant 0) true v c cap
  have term_:=bit w w (fun _=>false) v t cap
  have fence:s n=false:=PermissionExposedSentinel.read term_ (⟨0,by decide⟩:Fin [false].length)
  have heads (i:ℕ) (hi:i<n):t i=true:=by
    let I:Fin (List.replicate n true).length:=⟨i,by rw [List.length_replicate];exact hi⟩
    have art:=PermissionExposedSentinel.read write_ I
    change t (0+i:ℕ)=(List.replicate n true)[i]'I.isLt at art
    rw [Nat.zero_add,List.getElem_replicate] at art;exact art
  have same:view s b n=view c b n:=by
    rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    have less:b+i.val≤cap:=by have:=i.isLt;change _≤b+n;omega
    have first_:=term_.2 (b+i.val) less (.inr (by change n+1≤b+i.val;omega))
    have earlier:=write_.2 (b+i.val) less (.inr (by rw [List.length_replicate];change 0+n≤b+i.val;omega))
    exact first_.trans earlier
  simp only [program,Family.rows,rows_append,copy_template]
  change Head q 0 n ∧ view q (n+1) n=view m a n
  constructor
  · constructor
    · intro i hi;rw [Nat.zero_add]
      exact (copy_other n b (n+1) i s (.inl (by omega))).trans
        ((term_.2 i (by change i≤b+n;omega) (.inl hi)).trans (heads i hi))
    · rw [Nat.zero_add];exact (copy_other n b (n+1) n s (.inl (Nat.lt_succ_self _))).trans fence
  · exact (copy_value n b (n+1) s (.inr (by omega))).trans (same.trans saved)

#print axioms computed
end Paper7.PermissionExposedAnswerPrefix
