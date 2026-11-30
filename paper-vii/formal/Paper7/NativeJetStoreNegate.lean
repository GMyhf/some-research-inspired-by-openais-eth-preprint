import Paper7.NativeJetStoreFrame

/-! Actual ring negation uses two full subtraction passes and then
writes all resulting coordinate bits to the requested bank. -/
namespace Paper7.NativeJetStore
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

def negate (w ell e a d cap : ℕ):List Row:=
  let p:=cap+1;let q:=p+size w ell e
  PermissionJetLinearCells.full false w (ell*e) a a p++
    PermissionJetLinearCells.full false w (ell*e) p a q++copyRows (size w ell e) q d

theorem negated (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a d cap:ℕ) (x:AlgebraWord f w ell)
    (fit:a+size w ell (n+1)≤cap+1) (dest:d+size w ell (n+1)≤cap+1)
    (ax:rep f hm degree m a x):
    let out:=rows 0 m (negate w ell (n+1) a d cap)
    (∀j:ℕ,j≤cap → (j<d ∨ d+size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out d (-x):=by
  let e:=n+1;let p:=cap+1;let q:=p+size w ell e
  have first:=PermissionJetRingRegisters.linear f hm degree false m a a p x x fit fit ax ax
  have zero:rep f hm degree (rows 0 m (PermissionJetLinearCells.full false w (ell*e) a a p)) p (0:AlgebraWord f w ell):=by
    simpa only [act,Bool.false_eq_true,if_false,sub_self] using first.2
  have live:=PermissionJetRingRegisters.unchanged f hm degree x first.1 fit ax
  have second:=PermissionJetRingRegisters.linear f hm degree false _ p a q 0 x le_rfl
    (fit.trans (Nat.le_add_right _ _)) zero live
  have sign_:rep f hm degree (rows 0 (rows 0 m (PermissionJetLinearCells.full false w (ell*e) a a p))
      (PermissionJetLinearCells.full false w (ell*e) p a q)) q (-x):=by
    simpa only [act,Bool.false_eq_true,if_false,zero_sub] using second.2
  dsimp only;simp only [negate,rows_append]
  refine ⟨?_,copied f hm degree _ q d (-x) (Or.inr (dest.trans (Nat.le_add_right _ _))) sign_⟩
  intro j hj away
  exact ((copy_other _ _ _ j _ away).trans (second.1 j (by dsimp only [q,p];omega))).trans
    (first.1 j (by dsimp only [p];omega))

def negateT (w ell e a d cap:Term k):Family k:=
  let p:=cap.plus (.constant 1);let q:=p.plus (sizeT w ell e)
  .seq (.seq (PermissionJetLinearPrint.fullT false w (ell.times e) a a p)
    (PermissionJetLinearPrint.fullT false w (ell.times e) p a q)) (copyTemplate (sizeT w ell e) q d)

theorem negate_rows (w ell e a d cap:Term k) (v:Fin k→ℕ):
    (negateT w ell e a d cap).rows v=
      negate (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (d.eval v) (cap.eval v):=by
  simp only [negateT,Family.rows,PermissionJetLinearPrint.printed,copy_template,sizeT,Term.times_value,
    Term.plus,Term.eval,Bin.eval,negate,size]

#print axioms negated
end Paper7.NativeJetStore
