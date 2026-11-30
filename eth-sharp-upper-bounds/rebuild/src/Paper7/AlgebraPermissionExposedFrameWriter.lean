import Paper7.AlgebraPermissionExposedFrameBytes
import Paper7.AlgebraPermissionExposedWriteLoop
import Paper7.AlgebraPermissionCoordinateBlocks
import Paper7.AlgebraPermissionExposedPackingBits

/-! The tags used to frame a returned oracle file are physically
generated from its length, and every occupied datum is copied from
the actual raw stream. The output is the exact byte-level frame. -/
namespace Paper7.PermissionExposedFrameWriter
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation PermissionExposedReplyFrame PermissionExposedFrameBytes
  PermissionExposedWriteLoop PermissionExposedWriting PermissionExposedPublicPowers

theorem elem (f:ℕ→List Bool) (n W:ℕ) (sizes:∀i,(f i).length=W) (i j:ℕ) (hi:i<n) (hj:j<W):
    (tape f n)[W*i+j]?=(f i)[j]?:=by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    rw [extend_]
    have len:(tape f n).length=W*n:=(PermissionCoordinateBlocks.blocks_length f n W sizes).trans (Nat.mul_comm ..)
    by_cases earlier:i<n
    · have in_:W*i+j<(tape f n).length:=by
        rw [len,Nat.mul_comm W i,Nat.mul_comm W n]
        exact PermissionExposedPackingBits.offset_lt n W i j earlier hj
      rw [List.getElem?_append_left in_]
      exact ih i earlier
    · have eq:i=n:=by omega
      subst i;rw [List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left]

theorem strings (S:ℕ) (xs:List Bool):tape (block xs) (S+1)=bytes S xs:=by
  have two (i:ℕ):(block xs i).length=2:=rfl
  have len:(tape (block xs) (S+1)).length=2*(S+1):=(PermissionCoordinateBlocks.blocks_length _ _ _ two).trans (Nat.mul_comm ..)
  apply List.ext_getElem (len.trans (length_ ..).symm)
  intro j hj hk
  have inside:j<2*(S+1):=hj.trans_eq len
  let i:=j/2;let e:=j%2
  have ii:i<S+1:=by dsimp [i];omega
  have ee:e<2:=Nat.mod_lt _ (by decide)
  have pos:2*i+e=j:=by dsimp [i,e];omega
  have at_:=elem (block xs) (S+1) 2 two i e ii ee
  rw [pos,List.getElem?_eq_getElem hj] at at_
  have eq:e=0∨e=1:=by omega
  rcases eq with q|q
  · rw [q] at at_
    change some _=some (decide (i<xs.length)) at at_
    simpa only [bytes,List.getElem_ofFn,show j%2=0 from q,ite_true] using Option.some.inj at_
  · rw [q] at at_
    change some _=some ((xs[i]?).getD false) at at_
    simpa only [bytes,List.getElem_ofFn,if_neg (by omega:j%2≠0)] using Option.some.inj at_

theorem single (a src n i:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool) (cap:ℕ)
    (num:n.eval v=xs.length) (seen:view m (src.eval v) xs.length=xs)
    (before:src.eval v+xs.length≤a.eval v) (room:headAt (a.eval v) (i.eval v)+1≤cap):
    Writes cap (headAt (a.eval v) (i.eval v)) (block xs (i.eval v)) m (rows 0 m ((emitCell a src n i).rows v)):=by
  let j:=i.eval v;let b:=destination a i;let q:=dataT a i
  have bv:b.eval v=headAt (a.eval v) j:=head_value ..
  have qv:q.eval v=b.eval v+1:=(data_value ..).trans (congrArg (·+1) bv.symm)
  have area:b.eval v+1≤cap:=by rwa [bv]
  by_cases live:j<xs.length
  · let mid:=rows 0 m ((PermissionExposedWriting.single b b (fun _=>true)).rows v)
    have keep:=bit b b (fun _=>true) v m cap
    have at_:(src.plus i).eval v=src.eval v+j:=rfl
    have early:src.eval v+j<b.eval v:=by rw [bv];unfold headAt;omega
    have get:m (src.eval v+j:ℕ)=xs[j]:=by
      rw [view_ofFn] at seen
      have eq:=congrArg (fun l:List Bool=>l[j]?) seen
      dsimp only at eq
      rw [List.getElem?_eq_getElem (by simpa using live),List.getElem?_eq_getElem live] at eq
      simpa only [List.getElem_ofFn,Option.some.injEq] using eq
    have val:mid ((src.plus i).eval v)=xs[j]:=by rw [at_];exact (keep.2 _ (by omega) (Or.inl early)).trans get
    have datum:=bit (src.plus i) q id v mid cap
    rw [qv,val] at datum
    have yes:((inc i).minus n).eval v=(Term.constant 0:Term d).eval v:=by change j+1-n.eval v=0;omega
    rw [emitCell,Family.rows,if_pos yes]
    change Writes _ _ _ _ (rows 0 m (((PermissionExposedWriting.single b b (fun _=>true)).rows v)++_))
    rw [rows_append]
    have answer:=PermissionExposedWriting.append cap (b.eval v) [true] [xs[j]] m mid _ area keep datum
    simpa only [bv,PermissionExposedFrameBytes.block,j,decide_eq_true live,List.getElem?_eq_getElem live,Option.getD_some,List.cons_append,List.nil_append] using answer
  · let mid:=rows 0 m ((PermissionExposedWriting.single b b (fun _=>false)).rows v)
    have keep:=bit b b (fun _=>false) v m cap
    have datum:=bit q q (fun _=>false) v mid cap
    rw [qv] at datum
    have no:((inc i).minus n).eval v≠(Term.constant 0:Term d).eval v:=by change j+1-n.eval v≠0;omega
    rw [emitCell,Family.rows,if_neg no]
    change Writes _ _ _ _ (rows 0 m (((PermissionExposedWriting.single b b (fun _=>false)).rows v)++_))
    rw [rows_append]
    have answer:=PermissionExposedWriting.append cap (b.eval v) [false] [false] m mid _ area keep datum
    simpa only [bv,PermissionExposedFrameBytes.block,j,decide_eq_false live,List.getElem?_eq_none (by omega:xs.length≤j),Option.getD_none,List.cons_append,List.nil_append] using answer

theorem printed (a src n S:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (xs:List Bool) (cap:ℕ)
    (num:n.eval v=xs.length) (seen:view m (src.eval v) xs.length=xs)
    (before:src.eval v+xs.length≤a.eval v) (room:a.eval v+2*(S.eval v+1)≤cap):
    Writes cap (a.eval v) (bytes (S.eval v) xs) m (rows 0 m ((PermissionExposedFrameBytes.family a src n S).rows v)):=by
  rw [←strings]
  have lens (j:ℕ):(tape (block xs) j).length=2*j:=(PermissionCoordinateBlocks.blocks_length _ j 2 (fun _=>rfl)).trans (Nat.mul_comm ..)
  apply PermissionExposedWriteLoop.printed (inc S) _ v m (src.eval v+xs.length) (a.eval v) cap _ before (by rw [lens];exact room)
  intro j hj current same
  let z:=extend v j
  have read_:view current (src.eval v) xs.length=xs:=by
    apply Eq.trans _ seen;rw [view_ofFn,view_ofFn];apply congrArg List.ofFn;funext t
    exact same _ (Nat.add_lt_add_left t.isLt _)
  have lv (T:Term d):T.up.eval z=T.eval v:=Term.lifted ..
  have iv:(index_ d).eval z=j:=by simp only [z,index_,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
  have cell:=single a.up src.up n.up (index_ d) z current xs cap ((lv _).trans num) (by rw [lv];exact read_)
    (by rw [lv,lv];exact before) (by rw [lv,iv];unfold headAt;change j<S.eval v+1 at hj;omega)
  simpa only [iv,lv,lens,headAt] using cell

#print axioms printed
end Paper7.PermissionExposedFrameWriter
