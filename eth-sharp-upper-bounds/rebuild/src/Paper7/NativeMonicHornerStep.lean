import Paper7.NativeMonicHornerCells

namespace Paper7.NativeMonicHorner
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision

def stepRows (w n coeff acc z d:ℕ):List Row:=cells w n coeff acc z d (n+1)++
  PermissionCompanionScatter.copy w acc (n+1) (cellOut w d)

theorem step_computed (w n coeff acc z d:ℕ) (m:ℤ→Bool)
    (c a:Fin (n+1)→ℤ) (v:ℤ)
    (cf:coeff+w*(n+1)≤acc) (af:acc+w*(n+1)≤d) (zf:z+w≤acc)
    (cb:∀i:Fin (n+1),view m (coeff+w*i.val) w=encode w (c i:Word w))
    (ab:∀i:Fin (n+1),view m (acc+w*i.val) w=encode w (a i:Word w))
    (zb:view m z w=encode w (v:Word w)):
    let out:=rows 0 m (stepRows w n coeff acc z d)
    (∀j:ℕ,j<acc→ out j=m j) ∧
    ∀i:Fin (n+1),view out (acc+w*i.val) w=encode w (insert c a v i:Word w):=by
  have ad:acc≤d:=by omega
  have calc_:=cells_computed w n coeff acc z d (n+1) le_rfl m c a v (cf.trans ad) af (zf.trans ad) cb ab zb
  let now:=rows 0 m (cells w n coeff acc z d (n+1))
  have sep:∀i,i<n+1→acc+w*(n+1)≤cellOut w d i:=by
    intro i _
    have h:=(PermissionCompanionCell.room w (cellBase w d i)).2.1
    have b:d≤cellBase w d i:=Nat.le_add_right _ _
    exact af.trans (b.trans h)
  have copy_:=PermissionCompanionScatter.result w acc (n+1) (cellOut w d) now sep
  dsimp only
  rw [stepRows,rows_append]
  exact ⟨fun j hj=>(copy_.1 j (Or.inl hj)).trans (calc_.1 j (hj.trans_le ad)),
    fun i=>(copy_.2 i.val i.isLt).trans (calc_.2 i.val i.isLt)⟩

def cellBaseT (w d i:Term k):Term k:=d.plus ((PermissionCompanionCell.gapT w).times i)
def cellOutT (w d i:Term k):Term k:=PermissionCompanionCell.outT w (cellBaseT w d i)
def cellT (w n coeff acc z d i:Term k):Family k:=
  .branch i (.constant 0)
    (PermissionCompanionCell.rowsT w (acc.plus (w.times n)) (coeff.plus (w.times i)) z (cellBaseT w d i))
    (PermissionCompanionCell.rowsT w (acc.plus (w.times n)) (coeff.plus (w.times i))
      (acc.plus (w.times (i.minus (.constant 1)))) (cellBaseT w d i))
def step (w n coeff acc z d:Term k):Family k:=
  .seq (.each (n.plus (.constant 1)) (cellT w.up n.up coeff.up acc.up z.up d.up (.var (Fin.last k))))
    (.each (n.plus (.constant 1)) (copyTemplate w.up (cellOutT w.up d.up (.var (Fin.last k)))
      (acc.up.plus (w.up.times (.var (Fin.last k))))))

theorem cellBase_value (w d i:Term k) (v:Fin k→ℕ):
    (cellBaseT w d i).eval v=cellBase (w.eval v) (d.eval v) (i.eval v):=by
  simp only [cellBaseT,PermissionCompanionCell.gapT,Term.plus,Term.eval,Bin.eval,Term.times_value,
    cellBase,PermissionCompanionCell.gap]

theorem cellOut_value (w d i:Term k) (v:Fin k→ℕ):
    (cellOutT w d i).eval v=cellOut (w.eval v) (d.eval v) (i.eval v):=by
  simp only [cellOutT,PermissionCompanionCell.outT,PermissionCompanionCell.midT,Term.plus,Term.eval,Bin.eval,
    acc_term,cellBase_value,cellOut,PermissionCompanionCell.result,PermissionCompanionCell.middle]

theorem cell_printed (w n coeff acc z d i:Term k) (v:Fin k→ℕ):
    (cellT w n coeff acc z d i).rows v=cellRows (w.eval v) (n.eval v) (coeff.eval v)
      (acc.eval v) (z.eval v) (d.eval v) (i.eval v):=by
  simp only [cellT,Family.rows,PermissionCompanionCell.printed,Term.plus,Term.minus,Term.eval,Bin.eval,
    Term.times_value,cellBase_value,cellRows]
  split_ifs <;> rfl

theorem step_printed (w n coeff acc z d:Term k) (v:Fin k→ℕ):
    (step w n coeff acc z d).rows v=stepRows (w.eval v) (n.eval v) (coeff.eval v)
      (acc.eval v) (z.eval v) (d.eval v):=by
  simp only [step,Family.rows,cell_printed,copy_template,cellOut_value,Term.plus,Term.eval,Bin.eval,
    Term.times_value,Term.lifted,extend,Fin.lastCases_last,stepRows,cells,PermissionCompanionScatter.copy]

end Paper7.NativeMonicHorner
#print axioms Paper7.NativeMonicHorner.step_computed
#print axioms Paper7.NativeMonicHorner.step_printed
