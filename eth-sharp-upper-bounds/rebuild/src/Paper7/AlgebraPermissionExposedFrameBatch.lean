import Paper7.AlgebraPermissionExposedFrameNormalize
import Paper7.AlgebraPermissionExposedWriteLoop

/-! The whole batch compacts the raw frames in place. Already written
normalized words stay to the left of every future frame, so one fixed
loop handles varying source precisions without a normalization oracle. -/
namespace Paper7.PermissionExposedFrameBatch
open FinitePrecision NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
  CircuitLanguages.Preparation PermissionExposedReplyFrame PermissionExposedFrameNormalize PermissionExposedWriting
  PermissionExposedWriteLoop

def stride (S:Term d):=(Term.constant 2).times (S.plus (.constant 1))
def pos (a q i:Term d):=a.plus (q.times i)
def work (a S n:Term d):=(pos a (stride S) n).plus (.constant 1)
def body (h a S w n:Term d):Family (d+1):=let i:=ResidueSlices.index d
  PermissionExposedFrameNormalize.family h.up (pos a.up (stride S).up i) S.up w.up (pos a.up w.up i) (work a S n).up
def family (h a S w n:Term d):Family d:=.each n (body h a S w n)
theorem stride_ (S:Term d) (v:Fin d→ℕ):(stride S).eval v=2*(S.eval v+1):=by
  simp only [stride,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem position (a q i:Term d) (v:Fin d→ℕ):(pos a q i).eval v=a.eval v+q.eval v*i.eval v:=by
  simp only [pos,Term.times_value,Term.plus,Term.eval,Bin.eval]
theorem cast_frame (S k:ℕ) (a b:ℕ) (x:Word (k+1)) (m r:ℤ→Bool) (fits:k+1≤S)
    (frame:Seen a S k x m) (under:a+2*(S+1)≤b)
    (same:∀i : ℕ, a ≤ i → i < b → r i = m i):Seen a S k x r:=by
  constructor
  · intro i hi;exact (same _ (by unfold headAt;omega) (by unfold headAt;omega)).trans (frame.1 _ hi)
  · intro i hi;exact (same _ (by unfold headAt;omega) (by unfold headAt;omega)).trans (frame.2 _ hi)

theorem normalized (h a S w n:Term d) (v:Fin d→ℕ) (raw:ℤ→Bool) (ks:ℕ→ℕ) (ys:ℕ→ℤ)
    (fits:∀i<n.eval v,ks i+1≤S.eval v) (compression:w.eval v≤2*(S.eval v+1))
    (small:∀i<n.eval v,(ys i).natAbs<2^ks i)
    (inputs:∀i<n.eval v,Seen (a.eval v+2*(S.eval v+1)*i) (S.eval v) (ks i)
      (signed (h.eval v) (ys i):Word (ks i+1)) raw):
    let cells:=PermissionCoordinateInput.words (w.eval v) (n.eval v) (fun i=>(ys i:Word (w.eval v)))
    let out:=rows 0 raw ((family h a S w n).rows v)
    view out (a.eval v) cells.length=cells ∧ agree (a.eval v) out raw:=by
  let A:=a.eval v;let W:=w.eval v;let D:=2*(S.eval v+1);let N:=n.eval v;let top:=A+D*N
  let blocks:=fun i=>encode W (ys i:Word W)
  let run:=fun j=>rows 0 raw ((List.range j).flatMap fun i=>(body h a S w n).rows (extend v i))
  have size_ (i:ℕ):(tape blocks i).length=i*W:=PermissionCoordinateInput.bytes .. 
  have normalized_ (j:ℕ) (lim:j≤N):
      Writes top A (tape blocks j) raw (run j):=by
    induction j with
    | zero=>exact empty _ _ _
    | succ j ih=>
      have hj:j<N:=by omega
      let cur:=run j;let z:=extend v j;let ind:=ResidueSlices.index d
      have prior:=ih hj.le
      have right: A+D*(j+1)≤top:=Nat.add_le_add_left (Nat.mul_le_mul_left D lim) A
      have short':W*j≤D*j:=Nat.mul_le_mul_right j compression
      have next_:A+W*j+W≤top:=by
        have p:=Nat.mul_le_mul_right (j+1) compression
        change W*(j+1)≤D*(j+1) at p
        rw [Nat.mul_succ] at p;omega
      have here:Seen (A+D*j) (S.eval v) (ks j) (signed (h.eval v) (ys j):Word (ks j+1)) cur:=by
        apply cast_frame _ _ _ top _ raw cur (fits j hj) (inputs j hj) (by change A+D*j+D≤top;rw [Nat.mul_succ] at right;omega)
        intro i lo hi
        change A + D * j ≤ i at lo
        exact prior.2 i hi.le (Or.inr (by rw [size_,Nat.mul_comm j W];omega))
      have lv (T:Term d):T.up.eval z=T.eval v:=Term.lifted ..
      have iv:ind.eval z=j:=by simp only [ind,z,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
      have addr:(pos a.up (stride S).up ind).eval z=A+D*j:=by rw [position,Term.lifted,Term.lifted,iv,stride_]
      have dst:(pos a.up w.up ind).eval z=A+W*j:=by rw [position,Term.lifted,Term.lifted,iv]
      have tv:(work a S n).up.eval z=top+1:=by
        rw [Term.lifted];change (pos a (stride S) n).eval v+1=_;rw [position,stride_]
      have result_:=PermissionExposedFrameNormalize.normalized h.up (pos a.up (stride S).up ind) S.up w.up (pos a.up w.up ind) (work a S n).up z cur
        (ks j) (ys j) (small j hj) (by rw [lv];exact fits j hj) (by rw [addr,lv,tv];change A+D*j+D≤top+1;rw [Nat.mul_succ] at right;omega)
        (by rw [dst,lv,tv];exact next_.trans (Nat.le_succ _)) (by simpa only [addr,lv] using here)
      let nextMem:=rows 0 cur ((body h a S w n).rows z)
      have change_:run (j+1)=nextMem:=by simp only [run,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append];rfl
      have tail:Writes top (A+(tape blocks j).length) (blocks j) cur nextMem:=by
        rw [size_,Nat.mul_comm j W];unfold Writes
        have len:(blocks j).length=W:=PermissionCoordinateInput.enc_len ..
        rw [len];constructor
        · have actual:=result_.1
          change view nextMem ((pos a.up w.up ind).eval z) (w.up.eval z)=encode (w.up.eval z) (ys j:Word (w.up.eval z)) at actual
          rw [dst] at actual
          exact (congrArg (view nextMem (A+W*j)) (lv w).symm).trans
            (actual.trans (congrArg (fun t=>encode t (ys j:Word t)) (lv w)))
        · intro i hi area
          exact result_.2 i (by rw [tv];omega) (by simpa only [dst,lv] using area)
      rw [extend_,change_]
      exact PermissionExposedWriting.append top A _ _ raw cur nextMem (by rw [size_,Nat.mul_comm j W];omega) prior tail
  have complete:=normalized_ N le_rfl
  exact ⟨complete.1,fun i hi=>complete.2 i (by dsimp [top];omega) (Or.inl hi)⟩

#print axioms normalized
end Paper7.PermissionExposedFrameBatch
