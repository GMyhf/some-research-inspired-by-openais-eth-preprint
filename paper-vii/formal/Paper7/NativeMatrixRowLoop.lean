import Paper7.NativeMatrixRowStep
import Paper7.NativeJetFold
import Paper7.NativeJetZero

/-! One fixed program visits precisely the supplied real columns and
forms the complete original row sum in a reusable accumulator. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
namespace Paper7.NativeMatrixRow
open NativeBinary NativeCauchy NativePackets NativeCauchyMachine NativeOriginalMatrix
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat FinitePrecision
  PermissionJetRingRegisters PermissionJetProductCell PermissionCompanionPolynomial Polynomial
open scoped Polynomial BigOperators

def colTerm:Term 16:=(Term.var 8).plus (((Term.var 3).plus (.constant 1)).times (.var 15))
def flagTerm:Term 16:=(Term.var 14).plus (.var 15)
def inner:Family 16:=stage (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  (.var 7) colTerm (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) flagTerm
@[irreducible] def family:Family 15:=
  .seq (zeroTemplate (NativeJetStore.sizeT (.var 0) (.var 1) ((Term.var 2).plus (.constant 1))) (.var 12))
    (.each (.var 6) inner)

noncomputable def summand {R:Type} [CommRing R] {a B N:ℕ} (G:Layout a B) (T:Word (a+1)) (z:R)
    (p:Fin B) (i:Fin (G.rows p)) (col:Fin N→Fin (G.cols p)) (bits:Fin N→Bool) (j:ℕ):R:=
  if hj:j<N then (if bits ⟨j,hj⟩ then weights G T z p i (col ⟨j,hj⟩) else 0) else 0

theorem sum_finite {R:Type} [CommRing R] {a B N:ℕ} (G:Layout a B) (T:Word (a+1)) (z:R)
    (p:Fin B) (i:Fin (G.rows p)) (col:Fin N→Fin (G.cols p)) (bits:Fin N→Bool):
    (∑j∈Finset.range N,summand G T z p i col bits j)=
      ∑j:Fin N,if bits j then weights G T z p i (col j) else 0:=by
  rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp only [summand,dif_pos j.isLt]

theorem value (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell a B N:ℕ} (G:Layout a B) (T:Word (a+1)) (p:Fin B) (i:Fin (G.rows p))
    (col:Fin N→Fin (G.cols p)) (bits:Fin N→Bool) (z:AlgebraWord f w ell) (m:ℤ→Bool)
    (rowAt colsAt dataAt buffer base acc temp flags:ℕ)
    (rowfit:rowAt+(a+1)≤acc) (colfit:colsAt+(a+1)*N≤acc)
    (datafit:dataAt+w*(ell*(n+1)+(n+1))≤acc) (flagfit:flags+N≤acc)
    (banks:acc+NativeJetStore.size w ell (n+1)≤temp)
    (tempfit:temp+NativeJetStore.size w ell (n+1)≤buffer)
    (space:buffer+(2*(a+1)+w*(ell*(n+1)+(n+1)))≤base)
    (row:view m rowAt (a+1)=(BitStream.low (a+1) (G.rowSlot p i).val []).reverse)
    (cols:∀j:Fin N,view m (colsAt+(a+1)*j.val) (a+1)=
      (BitStream.low (a+1) (G.colSlot p (col j)).val []).reverse)
    (data:view m dataAt (w*(ell*(n+1)+(n+1)))=
      PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f))
    (flags_:∀j:Fin N,m (flags+j.val:ℕ)=bits j):
    let v:Fin 15→ℕ:=![w,ell,n,a,2^a,T.val,N,rowAt,colsAt,dataAt,buffer,base,acc,temp,flags]
    let out:=rows 0 m (family.rows v)
    (∀q:ℕ,q<acc → out q=m q) ∧
      rep f hm degree out acc (∑j:Fin N,if bits j then weights G T z p i (col j) else 0):=by
  let v:Fin 15→ℕ:=![w,ell,n,a,2^a,T.val,N,rowAt,colsAt,dataAt,buffer,base,acc,temp,flags]
  let body:=fun j=>inner.rows (extend v j)
  let mid:=rows 0 m (zeroRows (NativeJetStore.size w ell (n+1)) acc)
  have initialized:=NativeJetZero.initialized f hm degree w ell acc m
  have old (q:ℕ) (hq:q<acc):mid q=m q:=initialized.1 q (Or.inl hq)
  have step:∀j,j<N → ∀(mem:ℤ→Bool) (y:AlgebraWord f w ell),
      (∀q:ℕ,q<acc → mem q=m q) → rep f hm degree mem acc y →
      (∀q:ℕ,q<acc → rows 0 mem (body j) q=mem q) ∧
        rep f hm degree (rows 0 mem (body j)) acc (y+summand G T z p i col bits j):=by
    intro j hj mem y kept current
    have colbound:colsAt+(a+1)*j+(a+1)≤acc:=by
      have h:=Nat.mul_le_mul_left (a+1) (show j+1≤N by omega)
      rw [Nat.mul_add,Nat.mul_one] at h
      omega
    have row_:view mem rowAt (a+1)=(BitStream.low (a+1) (G.rowSlot p i).val []).reverse:=by
      apply Eq.trans ?_ row
      apply view_congr
      intro b hb
      exact kept _ (by omega)
    have col_:view mem (colsAt+(a+1)*j) (a+1)=
        (BitStream.low (a+1) (G.colSlot p (col ⟨j,hj⟩)).val []).reverse:=by
      apply Eq.trans ?_ (cols ⟨j,hj⟩)
      apply view_congr
      intro b hb
      exact kept _ (by omega)
    have data_:view mem dataAt (w*(ell*(n+1)+(n+1)))=
        PermissionJetInverseSource.file ell (array f hm degree z) (TruncatedProbeMenu.reduce w∘coeffs (n:=n) f):=by
      apply Eq.trans ?_ data
      apply view_congr
      intro b hb
      exact kept _ (by omega)
    have flag_:mem (flags+j:ℕ)=bits ⟨j,hj⟩:=(kept _ (by omega)).trans (flags_ ⟨j,hj⟩)
    have staged:=stage_value (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
      (.var 7) colTerm (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) flagTerm
      (extend v j) f hm degree rfl G T p i (col ⟨j,hj⟩) z y mem rfl rfl
    simp only [payload_value,source_length,colTerm,flagTerm,Term.plus,Term.times_value,Term.eval,Bin.eval] at staged
    have ran:=staged rowfit colbound datafit (by change flags+j<acc;omega) banks tempfit space row_ col_ data_ current
    change (∀q:ℕ,q<acc → rows 0 mem (body j) q=mem q) ∧
      rep f hm degree (rows 0 mem (body j)) acc (y+if mem (flags+j:ℕ) then weights G T z p i (col ⟨j,hj⟩) else 0) at ran
    rw [flag_] at ran
    simpa only [summand,dif_pos hj] using ran
  have result_:=NativeJetFold.additive f hm degree m mid acc N body (summand G T z p i col bits) old initialized.2 step
  rw [sum_finite] at result_
  have program:family.rows v=zeroRows (NativeJetStore.size w ell (n+1)) acc++NativeJetFold.runRows body N:=by
    rw [family]
    simp only [Family.rows,zero_template,NativeJetStore.sizeT,Term.times_value,Term.plus,Term.eval,Bin.eval]
    rfl
  dsimp only
  rw [program,rows_append]
  exact ⟨fun q hq=>(result_.1 q hq).trans (old q hq),result_.2⟩

#print axioms value
end Paper7.NativeMatrixRow
