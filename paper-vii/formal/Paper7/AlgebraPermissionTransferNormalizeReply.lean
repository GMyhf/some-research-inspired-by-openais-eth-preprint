import Paper7.AlgebraPermissionTransferPolarityProduct

/-! One returned p-bit word and its actual pin-polarity window share
a tape. The program manufactures both inverse factors, scans every
pin and leaves the normalized full-width word at a public address. -/
namespace Paper7.PermissionTransferNormalizeReply
open FinitePrecision NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def inv_ (p d:ℕ):=PermissionTransferOddInverse.slot p (d+p) p
def start (p d:ℕ):=inv_ p d+p
def stop (p d n:ℕ):=PermissionTransferPolarityScan.slot p (start p d) n
def invT (p d:Term u):=PermissionTransferOddInverse.slotT p (d.plus p) p
def startT (p d:Term u):=(invT p d).plus p
def stopT (p d n:Term u):=PermissionTransferPolarityScan.slotT p (startT p d) n
def code_ (p raw flags n one d:ℕ):List Row:=let inv:=inv_ p d;let a:=start p d
  PermissionTransferLiteral.code_ (-1) p one d (d+p)++PermissionTransferOddInverse.code_ p one (d+p) p++
  copyRows p raw a++PermissionTransferPolarityScan.code_ p d inv flags a n
def emit (p raw flags n one d:Term u):Family u:=let inv:=invT p d;let a:=startT p d
  .seq (.seq (.seq (PermissionTransferLiteral.emit (-1) p one d (d.plus p)) (PermissionTransferOddInverse.emit p one (d.plus p) p))
    (copyTemplate p raw a)) (PermissionTransferPolarityScan.emit p d inv flags a n)

theorem stop_eval (p d n:Term u) (v:Fin u→ℕ):(stopT p d n).eval v=stop (p.eval v) (d.eval v) (n.eval v):=by
  simp only [stopT,startT,invT,PermissionTransferOddInverse.slotT,PermissionTransferPolarityScan.slotT,Term.plus,Term.times_value,
    Term.eval,Bin.eval,stop,start,inv_,PermissionTransferOddInverse.slot,PermissionTransferPolarityScan.slot,PermissionTransferPolarityScan.stride]
theorem printed (p raw flags n one d:Term u) (v:Fin u→ℕ):(emit p raw flags n one d).rows v=
    code_ (p.eval v) (raw.eval v) (flags.eval v) (n.eval v) (one.eval v) (d.eval v):=by
  simp only [emit,Family.rows,PermissionTransferLiteral.printed,PermissionTransferOddInverse.printed,copy_template,PermissionTransferPolarityScan.printed,
    invT,startT,PermissionTransferOddInverse.slotT,Term.plus,Term.times_value,Term.eval,Bin.eval,code_,start,inv_,PermissionTransferOddInverse.slot]

theorem fold_eq (x u v:Word p) (f g:ℕ→Bool) (n:ℕ) (same:∀i<n,f i=g i):
    PermissionTransferPolarityScan.fold x u v f n=PermissionTransferPolarityScan.fold x u v g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [PermissionTransferPolarityScan.fold,PermissionTransferPolarityScan.fold,ih (fun i hi=>same i (by omega)),same n (by omega)]

theorem value (p raw flags n one d:ℕ) (m:ℤ→Bool) (x:Word p) (bits:ℕ→Bool) (rf:raw+p≤d) (ff:flags+n≤d) (ofit:one+p≤d)
    (src:view m raw p=encode p x) (data_:∀i<n,m (flags+i:ℕ)=bits i) (unit_:view m one p=encode p (1:Word p)):
    let R:=rows 0 m (code_ p raw flags n one d)
    (∀i:ℕ,i<d → R i=m i) ∧ view R (stop p d n) p=encode p (x*((PermissionTransferPolarityProduct.total p bits n)⁻¹:(Word p)ˣ)):=by
  let inv:=inv_ p d;let a:=start p d
  let s:=rows 0 m (PermissionTransferLiteral.code_ (-1) p one d (d+p))
  let t:=rows 0 s (PermissionTransferOddInverse.code_ p one (d+p) p);let u:=rows 0 t (copyRows p raw a)
  have di:d+p ≤ inv:=Nat.le_add_right ..
  have ia:inv+p≤a:=le_rfl
  obtain ⟨k1,minus⟩:=PermissionTransferLiteral.value (-1) p one d (d+p) m unit_ (by omega) le_rfl
  obtain ⟨k2,inverse⟩:=PermissionTransferOddInverse.value p one (d+p) p s (by omega) ((below_view m s d one p k1 ofit).trans unit_)
  have k3 (j:ℕ) (hj:j<a):u j=t j:=copy_other _ _ _ _ t (.inl hj)
  have old (j:ℕ) (hj:j<d):t j=m j:=(k2 j (by omega)).trans (k1 j hj)
  have seen (i:ℕ) (hi:i<n):u (flags+i:ℕ)=bits i:=(k3 _ (by omega)).trans ((old _ (by omega)).trans (data_ i hi))
  have rc:view u a p=encode p x:=(copy_value p raw a t (.inl (by omega))).trans ((below_view m t d raw p old rf).trans src)
  have factor:view u inv p=encode p (PermissionTransferOddInverse.value_ p p):=(below_view t u a inv p k3 ia).trans inverse
  have neg:view u d p=encode p (-1:Word p):=by
    rw [below_view t u a d p k3 (by omega),below_view s t (d+p) d p k2 le_rfl]
    simpa only [Int.cast_neg,Int.cast_one] using minus
  obtain ⟨keep,val⟩:=PermissionTransferPolarityScan.value p d inv flags a n u x (-1) _ (by omega) ia (by omega) neg factor rc
  have trueBits:∀i<n,u (↑flags+↑i)=bits i:=fun i hi=>by simpa only [←Nat.cast_add] using seen i hi
  rw [fold_eq _ _ _ _ bits n trueBits,PermissionTransferPolarityProduct.fold_] at val
  rw [code_,rows_append,rows_append,rows_append]
  exact ⟨fun i hi=>(keep i (by omega)).trans ((k3 i (by omega)).trans (old i hi)),val⟩

#print axioms printed
#print axioms value
end Paper7.PermissionTransferNormalizeReply
