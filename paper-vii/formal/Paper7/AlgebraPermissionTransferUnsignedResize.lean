import Paper7.AlgebraPermissionTransferLiteral

/-! Copy the overlapping low bits and explicitly clear every extra
target bit. The physical block accepts arbitrary source and target
widths and exactly resizes a bounded magnitude. -/
namespace Paper7.PermissionTransferUnsignedResize
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def code_ (p w a d:ℕ):List Row:=let n:=min p w;copyRows n a d++zeroRows (w-n) (d+n)
def emit (p w a d:Term u):Family u:=let n:=p.minus (p.minus w)
  .seq (copyTemplate n a d) (zeroTemplate (w.minus n) (d.plus n))

theorem printed (p w a d:Term u) (v:Fin u→ℕ):(emit p w a d).rows v=code_ (p.eval v) (w.eval v) (a.eval v) (d.eval v):=by
  simp only [emit,Family.rows,copy_template,zero_template,Term.minus,Term.plus,Term.eval,Bin.eval,code_]
  rw [show p.eval v-(p.eval v-w.eval v)=min (p.eval v) (w.eval v) by omega]

theorem value (p w a d:ℕ) (m:ℤ→Bool) (x:ℕ) (small:x<2^p) (fit:a+p≤d) (raw:view m a p=BitStream.low p x []):
    let R:=rows 0 m (code_ p w a d)
    (∀t:ℕ,t<d → R t=m t) ∧ view R d w=BitStream.low w x []:=by
  let n:=min p w;let t:=rows 0 m (copyRows n a d);let u:=rows 0 t (zeroRows (w-n) (d+n))
  have np:n≤p:=min_le_left ..;have nw:n≤w:=min_le_right ..
  have inp:view m a n=BitStream.low n x []:=by
    apply (low_at ..).mpr;intro i;exact (low_at ..).mp raw ⟨i.val,i.isLt.trans_le np⟩
  have vp:view t d n=BitStream.low n x []:=(copy_value n a d m (.inl (by omega))).trans inp
  have zz:view u (d+n) (w-n)=BitStream.low (w-n) 0 []:=zero_value _ _ _
  have prior (j:ℕ) (hj:j<d+n):u j=t j:=map_old (w-n) _ _ (d+n) _ t j hj
  rw [code_,rows_append]
  refine ⟨fun j hj=>(prior j (by omega)).trans (copy_other _ _ _ _ m (.inl hj)),(low_at ..).mpr ?_⟩
  intro i
  by_cases hi:i.val<n
  · exact (prior (d+i) (by omega)).trans ((low_at ..).mp vp ⟨i.val,hi⟩)
  · have pos:p ≤ i.val:=by dsimp [n] at hi;have:=i.isLt;omega
    have si:i.val-n<w-n:=by have:=i.isLt;omega
    have got: u (d+n+(i.val-n):ℕ)=false:=by
      simpa only [Nat.zero_testBit] using (low_at ..).mp zz ⟨i.val-n,si⟩
    rw [show d+n+(i.val-n)=d+i.val by omega] at got
    exact got.trans (Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) pos))).symm

#print axioms printed
#print axioms value
end Paper7.PermissionTransferUnsignedResize
