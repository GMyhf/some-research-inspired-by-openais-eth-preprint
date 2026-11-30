import Paper7.AlgebraPermissionExposedRecordWriter
import Paper7.AlgebraPermissionExposedEnvelopeFields

/-! Prefix an existing physical payload by two measured unary fields.
The original payload is copied from the same tape, with its precise
length and every trailing zero preserved. -/
namespace Paper7.PermissionExposedTwoHeaders
open NativeBinary PermissionExposedWriting PermissionBareHeader WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def next (a n:Term d):=(a.plus n).plus (.constant 1)
def headLen (h k:Term d):=(h.plus (.constant 1)).plus (k.plus (.constant 1))
def headers (h k a:Term d):Family d:=.seq (PermissionExposedRecordWriter.unary h a)
  (PermissionExposedRecordWriter.unary k (next a h))
def program (source len h k dst:Term d):Family d:=.seq (headers h k dst)
  (copyTemplate len source (next (next dst h) k))

theorem first_ (h k a:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ) (fits:a.eval v+(h.eval v+1)+(k.eval v+1)≤cap):
    Writes cap (a.eval v) (delimiter (h.eval v)++delimiter (k.eval v)) m (rows 0 m ((headers h k a).rows v)):=by
  let s:=rows 0 m ((PermissionExposedRecordWriter.unary h a).rows v)
  have pre:=PermissionExposedRecordWriter.unary_bytes h a v m cap (by omega)
  have following: (next a h).eval v=a.eval v+(h.eval v+1):=by change a.eval v+h.eval v+1=_;omega
  have after_:=PermissionExposedRecordWriter.unary_bytes k (next a h) v s cap (by rw [following];omega)
  have right_:Writes cap (a.eval v+(delimiter (h.eval v)).length) (delimiter (k.eval v)) s (rows 0 s ((PermissionExposedRecordWriter.unary k (next a h)).rows v)):=by
    rw [PermissionExposedEnvelopeFields.delim_len,←following];exact after_
  rw [headers,Family.rows,rows_append]
  exact PermissionExposedWriting.append cap (a.eval v) _ _ m s _ (by rw [PermissionExposedEnvelopeFields.delim_len];omega) pre right_

theorem written (source len h k dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool)
    (size_:len.eval v=xs.length) (input:view m (source.eval v) xs.length=xs) (fresh:source.eval v+xs.length≤dst.eval v):
    view (rows 0 m ((program source len h k dst).rows v)) (dst.eval v) ((headLen h k).eval v+xs.length)=
      (delimiter (h.eval v)++delimiter (k.eval v))++xs:=by
  let a:=dst.eval v;let b:=source.eval v;let s:=rows 0 m ((headers h k dst).rows v)
  let pre:=delimiter (h.eval v)++delimiter (k.eval v);let nextA:=a+pre.length
  let cap:=nextA+xs.length
  have pl:pre.length=h.eval v+1+(k.eval v+1):=by simp only [pre,List.length_append,PermissionExposedEnvelopeFields.delim_len]
  have first:=first_ h k dst v m cap (by change a+(_+1)+(_+1)≤a+pre.length+xs.length;rw [pl];omega)
  have head:Writes cap a pre m s:=first
  have sub:view s b xs.length=xs:=by
    apply Eq.trans _ input;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    have j:b+i.val<a:=lt_of_lt_of_le (Nat.add_lt_add_left i.isLt b) fresh
    exact head.2 _ (by change _≤a+pre.length+xs.length;omega) (.inl j)
  have loc:(next (next dst h) k).eval v=nextA:=by
    change a+h.eval v+1+k.eval v+1=a+pre.length;rw [pl];omega
  let out:=rows 0 s (copyRows xs.length b nextA)
  have data:view out nextA xs.length=xs:=(copy_value _ _ _ s (.inl (fresh.trans (Nat.le_add_right ..)))).trans sub
  have old:view out a pre.length=pre:=by
    apply Eq.trans _ head.1;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext i
    exact copy_other xs.length b nextA (a+i.val) s (.inl (Nat.add_lt_add_left i.isLt a))
  rw [program,Family.rows,rows_append,copy_template,size_,loc,show (headLen h k).eval v=pre.length from pl.symm,view_append]
  exact congrArg₂ List.append old data

#print axioms written
end Paper7.PermissionExposedTwoHeaders
