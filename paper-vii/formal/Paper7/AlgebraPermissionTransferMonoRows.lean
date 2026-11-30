import Paper7.AlgebraPermissionTransferWordPower
import Paper7.AlgebraPermissionTransferFourRows

/-! Homogeneous monomials are computed from the four stored entries;
all four exponents drive actual word multiplication loops. -/
namespace Paper7.PermissionTransferMonoRows
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  PermissionGaussianRectangle PermissionTransferFourRows PermissionTransferWordPower PermissionTransferCompute

def stop (w a i j k l:ℕ):=slot w (slot w (slot w (slot w a i) j) k) l
def stopT (w a i j k l:Term u):=slotT w (slotT w (slotT w (slotT w a i) j) k) l
def code_ (w x one a i j k l:ℕ):List Row:=let b:=slot w a i;let c:=slot w b j;let d:=slot w c k
  copyRows w one a++PermissionTransferWordPower.code_ w a (addr w x 2 0 0) i++PermissionTransferWordPower.code_ w b (addr w x 2 0 1) j++
    PermissionTransferWordPower.code_ w c (addr w x 2 1 0) k++PermissionTransferWordPower.code_ w d (addr w x 2 1 1) l
def emit (w x one a i j k l:Term u):Family u:=let b:=slotT w a i;let c:=slotT w b j;let d:=slotT w c k
  let cell (y z:ℕ):=PermissionGaussianSchurTable.atT w x (.constant 2) (.constant y) (.constant z)
  .seq (.seq (.seq (.seq (copyTemplate w one a) (PermissionTransferWordPower.emit w a (cell 0 0) i))
    (PermissionTransferWordPower.emit w b (cell 0 1) j)) (PermissionTransferWordPower.emit w c (cell 1 0) k))
    (PermissionTransferWordPower.emit w d (cell 1 1) l)

theorem stopped (w a i j k l:Term u) (p:Fin u→ℕ):(stopT w a i j k l).eval p=stop (w.eval p) (a.eval p) (i.eval p) (j.eval p) (k.eval p) (l.eval p):=by
  simp only [stopT,slotT,Term.plus,Term.times_value,Term.eval,Bin.eval,stop,slot]

theorem printed (w x one a i j k l:Term u) (p:Fin u→ℕ):(emit w x one a i j k l).rows p=
    code_ (w.eval p) (x.eval p) (one.eval p) (a.eval p) (i.eval p) (j.eval p) (k.eval p) (l.eval p):=by
  simp only [emit,Family.rows,copy_template,PermissionTransferWordPower.printed,PermissionGaussianSchurTable.atT,slotT,
    Term.plus,Term.times_value,Term.eval,Bin.eval,code_,slot,addr]

theorem phase (w a pos f n:ℕ) (orig m:ℤ→Bool) (x y:Word w) (room:a≤pos) (fit:f+w≤a)
    (factor:view orig f w=encode w x) (src:view m pos w=encode w y) (old:∀j:ℕ,j<a → m j=orig j):
    let R:=rows 0 m (PermissionTransferWordPower.code_ w pos f n)
    (∀j:ℕ,j<a → R j=orig j) ∧ view R (slot w pos n) w=encode w (y*x^n):=by
  obtain ⟨low,v⟩:=PermissionTransferWordPower.value w pos f n m y x (fit.trans room) src ((below_view orig m a f w old fit).trans factor)
  exact ⟨fun j hj=>(low j (by change j<a at hj;omega)).trans (old j hj),v⟩

def number (x:Four) (i j k l:ℕ):ℤ:=x.a^i*x.b^j*x.c^k*x.d^l

theorem value (w x one a i j k l:ℕ) (m:ℤ→Bool) (v:Four) (bank:x+w*4≤a) (fit:one+w≤a)
    (src:Holds w x m v) (unit_:view m one w=encode w (1:Word w)):
    let R:=rows 0 m (code_ w x one a i j k l)
    (∀t:ℕ,t<a → R t=m t) ∧ view R (stop w a i j k l) w=encode w (number v i j k l:Word w):=by
  let b:=slot w a i;let c:=slot w b j;let d:=slot w c k
  let s:=rows 0 m (copyRows w one a)
  let t:=rows 0 s (PermissionTransferWordPower.code_ w a (addr w x 2 0 0) i)
  let u:=rows 0 t (PermissionTransferWordPower.code_ w b (addr w x 2 0 1) j)
  let z:=rows 0 u (PermissionTransferWordPower.code_ w c (addr w x 2 1 0) k)
  have bound (y z:ℕ) (hy:y<2) (hz:z<2):addr w x 2 y z+w≤a:=(bounded hy hz w x).trans bank
  have m₀ (t₀:ℕ) (ht:t₀<a):s t₀=m t₀:=copy_other _ _ _ _ _ (.inl ht)
  have s₀:view s a w=encode w (1:Word w):=(copy_value _ _ _ m (.inl fit)).trans unit_
  have ab:a≤b:=Nat.le_add_right ..
  have bc:b≤c:=Nat.le_add_right ..
  have cd:c≤d:=Nat.le_add_right ..
  obtain ⟨p₁,v₁⟩:=phase w a a _ i m s (v.a:Word w) 1 le_rfl (bound 0 0 (by decide) (by decide)) (src 0 0 (by decide) (by decide)) s₀ m₀
  obtain ⟨p₂,v₂⟩:=phase w a b _ j m t (v.b:Word w) _ ab (bound 0 1 (by decide) (by decide)) (src 0 1 (by decide) (by decide)) v₁ p₁
  obtain ⟨p₃,v₃⟩:=phase w a c _ k m u (v.c:Word w) _ (ab.trans bc) (bound 1 0 (by decide) (by decide)) (src 1 0 (by decide) (by decide)) v₂ p₂
  obtain ⟨p₄,v₄⟩:=phase w a d _ l m z (v.d:Word w) _ ((ab.trans bc).trans cd) (bound 1 1 (by decide) (by decide))
    (src 1 1 (by decide) (by decide)) v₃ p₃
  simp only [code_,rows_append]
  refine ⟨p₄,?_⟩
  simpa only [one_mul,number,Int.cast_mul,Int.cast_pow] using v₄

#print axioms printed
#print axioms value
end Paper7.PermissionTransferMonoRows
