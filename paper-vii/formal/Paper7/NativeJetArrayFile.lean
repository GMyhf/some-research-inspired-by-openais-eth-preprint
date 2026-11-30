import Paper7.NativeJetStore

/-! A live physical ring register determines its entire canonical
finite coordinate file, not merely any one queried coordinate. -/
namespace Paper7.NativeJetArrayFile
open NativeBinary FinitePrecision PermissionCoordinateInput PermissionJetRingRegisters
  PermissionJetProductCell Polynomial
open scoped Polynomial

theorem collected (w N a:ℕ) (x:ℕ→Word w) (m:ℤ→Bool)
    (fields:∀i,i<N → view m (a+w*i) w=encode w (x i)):
    view m a (N*w)=words w N x:=by
  induction N with
  | zero=>simp only [Nat.zero_mul,view,words,List.range_zero,List.flatMap_nil]
  | succ N ih=>
    have first:=ih (fun i hi=>fields i (by omega))
    have last:=fields N (by omega)
    have split:words w (N+1) x=words w N x++encode w (x N):=by
      simp only [words,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [Nat.add_mul,Nat.one_mul,view_append,split,first,Nat.mul_comm N w,last]

theorem array_file (w ell e a:ℕ) (pos:0<e) (m:ℤ→Bool) (x:ℕ→ℕ→Word w)
    (cells:holds m ell e a x):
    view m a (NativeJetStore.size w ell e)=xBlock w ell e x:=by
  rw [NativeJetStore.size,Nat.mul_comm w (ell*e)]
  apply collected
  intro q hq
  have row:q/e<ell:=(Nat.div_lt_iff_lt_mul pos).2 hq
  have col:q%e<e:=Nat.mod_lt _ pos
  have index:(q/e)*e+q%e=q:=by
    have h:=Nat.mod_add_div q e
    rw [Nat.mul_comm e (q/e)] at h
    omega
  simpa only [slot,index] using cells (q/e) (q%e) row col

theorem represented (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a:ℕ) (x:AlgebraWord f w ell) (cells:rep f hm degree m a x):
    view m a (NativeJetStore.size w ell (n+1))=xBlock w ell (n+1) (array f hm degree x):=
  array_file w ell (n+1) a (by omega) m (array f hm degree x) cells

#print axioms represented
end Paper7.NativeJetArrayFile
