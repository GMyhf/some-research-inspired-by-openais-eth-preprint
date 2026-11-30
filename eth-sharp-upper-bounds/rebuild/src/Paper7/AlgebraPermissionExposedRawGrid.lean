import Paper7.AlgebraPermissionExposedFrameBatch
import Paper7.AlgebraPermissionExposedPostState

/-! Concatenate all framed oracle files in their actual sample order.
Compacting that stream yields exactly the existing Cramer input in
memory, preserving the original signed formula prefix byte-for-byte. -/
namespace Paper7.PermissionExposedRawGrid
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  PermissionExposedFrameBatch PermissionExposedFrameNormalize PermissionExposedReplyFrame PermissionExposedFrameBytes

def blocks (S n:ℕ) (xs:ℕ→List Bool):List Bool:=(List.range n).flatMap (fun i=>bytes S (xs i))
theorem length_ (S n:ℕ) (xs:ℕ→List Bool):(blocks S n xs).length=n*(2*(S+1)):=by
  exact PermissionCoordinateBlocks.blocks_length _ _ _ (fun _=>PermissionExposedFrameBytes.length_ ..)
theorem slot (S n a i:ℕ) (xs:ℕ→List Bool) (m:ℤ→Bool) (hi:i<n)
    (stored:view m a (blocks S n xs).length=blocks S n xs):view m (a+2*(S+1)*i) (2*(S+1))=bytes S (xs i):=by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    have split_:blocks S (n+1) xs=blocks S n xs++bytes S (xs n):=by
      simp only [blocks,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split_] at stored
    obtain ⟨first,last⟩:=view_split m a _ _ stored
    by_cases prior:i<n
    · exact ih i prior first
    · have eq:i=n:=by omega
      subst i;simpa only [length_,PermissionExposedFrameBytes.length_,Nat.mul_comm n (2*(S+1))] using last

theorem compacted (h a S w n:Term d) (v:Fin d→ℕ) (pre:List Bool) (xs:ℕ→List Bool) (ks:ℕ→ℕ) (ys:ℕ→ℤ)
    (begin_:a.eval v=pre.length) (fits:∀i<n.eval v,ks i+1≤S.eval v) (comp:w.eval v≤2*(S.eval v+1))
    (small:∀i<n.eval v,(ys i).natAbs<2^ks i)
    (raw_:∀i<n.eval v,xs i=encode (ks i+1) (signed (h.eval v) (ys i):Word (ks i+1))):
    let replies:=blocks (S.eval v) (n.eval v) xs
    let words:=PermissionCoordinateInput.words (w.eval v) (n.eval v) (fun i=>(ys i:Word (w.eval v)))
    let out:=rows 0 (memory (pre++replies)) ((PermissionExposedFrameBatch.family h a S w n).rows v)
    agree (pre++words).length out (memory (pre++words)):=by
  let A:=a.eval v;let E:=S.eval v;let N:=n.eval v;let W:=w.eval v
  let frames:=blocks E N xs;let m:=memory (pre++frames)
  let data_:=PermissionCoordinateInput.words W N (fun i=>(ys i:Word W))
  let mem:=rows 0 m ((PermissionExposedFrameBatch.family h a S w n).rows v)
  have initial:view m A frames.length=frames:=by
    rw [show A=pre.length+0 from by rw [Nat.add_zero];exact begin_];exact (suffix_view pre frames 0 _).trans (memory_view _)
  have seen (i:ℕ) (hi:i<N):Seen (A+2*(E+1)*i) E (ks i) (signed (h.eval v) (ys i):Word (ks i+1)) m:=by
    have one:=slot E N A i xs m hi initial
    rw [raw_ i hi] at one
    exact observed E (ks i) _ _ m (fits i hi) one
  obtain ⟨converted,save⟩:=PermissionExposedFrameBatch.normalized h a S w n v m ks ys fits comp small seen
  have pre_:view mem 0 pre.length=pre:=by
    apply Eq.trans _ (memory_view pre)
    simp only [view_ofFn];apply congrArg List.ofFn;funext i;rw [Nat.zero_add]
    exact (save i.val (i.isLt.trans_eq begin_.symm)).trans (prefix_memory pre frames i.val i.isLt)
  apply PermissionExposedPostState.views_agree
  apply Eq.trans _ (memory_view (pre++data_)).symm
  change view mem 0 (pre++data_).length=_
  rw [List.length_append,view_append,pre_,Nat.zero_add,←begin_]
  exact congrArg (pre++·) converted

#print axioms compacted
end Paper7.PermissionExposedRawGrid
