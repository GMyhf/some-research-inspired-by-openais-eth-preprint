import Paper7.NormalBarrierSparseResidualPoint
import Paper7.NormalBarrierSparseResidualSeed
import Paper7.NormalBarrierBallScan

namespace Paper7.NormalBarrier.SparseResidual
open LowWeight LowWeight.Physical CircuitEncoding NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public BooleanTree Interpreter Flat
open CapacityPatternsFinite (volume)
def zAt (S:Term k):=maskAt S
def oAt (S W:Term k):=(zAt S).plus W
def rowsAt (S W:Term k):=(oAt S W).plus W
def mask (S W R:Term k):=(rowsAt S W).plus (W.times R)
def limit (S W R:Term k):=(mask S W R).plus W
def body (S W R:Term k):=consult S W R (zAt S) (oAt S W) (rowsAt S W) (mask S W R) (limit S W R)
def verdict (S W R:Term k):=resultAt S W (limit S W R)
def program:Family 4:=
  let S:Term 4:=.var 0;let W:Term 4:=.var 1;let R:Term 4:=.var 2;let D:Term 4:=.var 3
  Scan.code (body S W R) (verdict S W R) (mask S W R) W D
def dims (C:Circuit (Fin w)) (n d:ℕ):Fin 4→ℕ:=![(sourceFile C).length,w,n,d]
def testValue (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n d:ℕ) (f:ℕ→Finset (Fin w)):Bool:=
  (states w d).any (fun xs=>residual C f n (ones Z O xs))

theorem reader (S W R:Term k) (v:Fin k→ℕ) (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n:ℕ) (f:ℕ→Finset (Fin w))
    (size_:S.eval v=(sourceFile C).length) (wid:W.eval v=w) (num:R.eval v=n):
    Scan.Reader (body S W R) (verdict S W R) (mask S W R) W v (init C Z O n f) (fun xs=>residual C f n (ones Z O xs)):=by
  let z:=2+(sourceFile C).length;let o:=z+w;let a:=o+w;let b:=a+w*n;let h:=b+w
  have zv:(zAt S).eval v=z:=by change 2+S.eval v=_;rw [size_]
  have ov:(oAt S W).eval v=o:=by change (zAt S).eval v+W.eval v=_;rw [zv,wid]
  have av:(rowsAt S W).eval v=a:=by change (oAt S W).eval v+W.eval v=_;rw [ov,wid]
  have bv:(mask S W R).eval v=b:=by change (rowsAt S W).eval v+(W.times R).eval v=_;rw [Term.times_value,av,wid,num]
  have hv:(limit S W R).eval v=h:=by change (mask S W R).eval v+W.eval v=_;rw [bv,wid]
  have z_:2≤z:=by dsimp [z];omega
  have o_:o=z+w:=rfl;have a_:a=o+w:=rfl;have b_:b=a+w*n:=rfl;have h_:h=b+w:=rfl
  obtain ⟨code,zero,one,rows_,_,_,_⟩:=startup C Z O n f
  refine ⟨by rw [bv];omega,?_⟩;intro m xs _ keep curr
  let base:=init C Z O n f
  have windows (a':ℕ) (g:Fin w→Bool) (lo:2≤a') (hi:a'+w≤b) (given:WindowBits base a' g):
      WindowBits m a' g:=fun i=>(keep (a'+i.val) (by omega) (by rw [bv];have p:=i.isLt;omega)).trans (given i)
  have eq (j:ℕ) (hj:j<n):a+w*j+w≤b:=by
    have h0:=Nat.mul_le_mul_left w hj;rw [Nat.mul_succ] at h0;omega
  have rd:CodeReady C m:=by
    intro i hi
    have zl:z=2+(sourceFile C).length:=rfl
    exact (keep (2+i) (by omega) (by rw [bv];omega)).trans (code i hi)
  have result:=evaluated S W R (zAt S) (oAt S W) (rowsAt S W) (mask S W R) (limit S W R) v m C Z O f xs size_ wid
    (by rw [hv,size_];change z≤h;omega) rd (by rw [zv,ov,bv,hv];omega)
    (zv ▸ windows z _ z_ (by omega) zero) (ov ▸ windows o _ (by omega) (by omega) one)
    (fun i=>curr i.val (wid ▸ i.isLt)) (by rw [av,num,hv];intro j hj;exact (eq j hj).trans (by omega))
    (by rw [av,num];intro j hj;exact windows _ _ (by omega) (eq j hj) (rows_ j hj))
  refine ⟨num ▸ result.1,?_⟩
  intro j hj;apply result.2 j;change j<(mask S W R).eval v+W.eval v;exact hj

theorem scanned (C:Circuit (Fin w)) (Z O:Finset (Fin w)) (n d:ℕ) (f:ℕ→Finset (Fin w)):
    let m:=init C Z O n f;let old:=QuadraticVerifier.RankReduction.Physical.Walsh.Replay.iterateRows (program.rows (dims C n d)) m
    let B:=volume w d
    (∀j<B-1,old (j+1) 0=false) ∧ old B 0=true ∧ old B 1=testValue C Z O n d f:=by
  let S:Term 4:=.var 0;let W:Term 4:=.var 1;let R:Term 4:=.var 2;let D:Term 4:=.var 3;let v:=dims C n d
  obtain ⟨_,_,_,_,bits,_,empty⟩:=startup C Z O n f
  have addr:(mask S W R).eval v=2+(sourceFile C).length+w+w+w*n:=by
    change (rowsAt S W).eval v+(W.times R).eval v=_;rw [Term.times_value];rfl
  have first_:Scan.Mask ((mask S W R).eval v) (W.eval v) (init C Z O n f) (List.replicate (W.eval v) false):=addr ▸ bits
  exact (Scan.evaluated (body S W R) (verdict S W R) (mask S W R) W D v (init C Z O n f)
    (fun xs=>residual C f n (ones Z O xs)) (reader S W R v C Z O n f rfl rfl rfl) first_ empty).2

end Paper7.NormalBarrier.SparseResidual
#print axioms Paper7.NormalBarrier.SparseResidual.scanned

