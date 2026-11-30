import Paper7.DegreeThreeInitialHeader
import Paper7.DegreeThreeInitialValues

/-! Actual ordinary arithmetic computes every successor on the base
ring, including each literal clause path and the final wraparound. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Initial
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints
set_option maxHeartbeats 400000

def nextIndex (n m:ℕ) (v:Base.Vertex n m):ℕ:=(Base.ids n m (Base.next (fun _=>0) v)).val

theorem clause_values:Numbers.N (key header (n:=fun p=>p.2*12))
    (fun z=>nextIndex z.1.1 z.1.2 (Base.clause (finProdFinEquiv.symm z.2).1 (finProdFinEquiv.symm z.2).2)):=by
  let count:=fun p:Header=>p.2*12
  let u:=key header (n:=count)
  let q:=fun z:Item count=>finProdFinEquiv.symm z.2
  have nv:=(source header count).then_ (n_file.reindex Sigma.fst)
  have row:Numbers.N u (fun z=>(q z).1.val):=quot (ordinal header count) (const u 12) (fun _=>by decide)
  have col:Numbers.N u (fun z=>(q z).2.val):=rem_ (ordinal header count) (const u 12) (fun _=>by decide)
  have table_:=lookup clauseValue (fun z=>(q z).2) col
  apply (plus (mul nv (const u 2)) (plus (mul row (const u 12)) table_)).congr
  intro z
  change tally (z.1.1*2+((q z).1.val*12+clauseValue (q z).2))=
    tally (Base.ids z.1.1 z.1.2 (Base.next (fun _=>0) (Base.clause (q z).1 (q z).2))).val
  rw [clause_end]
  congr 1
  omega

theorem connector_values:Numbers.N (key header (n:=fun _=>3))
    (fun z=>nextIndex z.1.1 z.1.2 (Base.connector z.2)):=by
  let u:=key header (n:=fun _=>3)
  have root:=source header (fun _=>3)
  have nv:=root.then_ (n_file.reindex Sigma.fst)
  have mv:=root.then_ (m_file.reindex Sigma.fst)
  have i:=ordinal header (fun _=>3)
  have offset:=plus (mul nv (const u 2)) (plus (mul mv (const u 12)) (plus i (const u 1)))
  apply (chooseN (equals i (const u 2)) (const u 0) offset).congr
  intro z
  change tally (if decide (z.2.val=2) then 0 else z.1.1*2+(z.1.2*12+(z.2.val+1)))=
    tally (Base.ids z.1.1 z.1.2 (Base.next (fun _=>0) (Base.connector z.2))).val
  rw [connector_end]
  simp only [decide_eq_true_eq,show z.2.val=2 ↔ z.2=2 from (Fin.val_inj (a:=z.2) (b:=2))]
  congr 1

theorem main_ends:Numbers.N (key header (n:=fun p=>Base.N p.1 p.2))
    (fun z=>nextIndex z.1.1 z.1.2 ((Base.ids z.1.1 z.1.2).symm z.2)):=by
  let right:=fun (p:Header) (j:Fin (p.2*12+3))=>
    (Sum.inr ((finProdFinEquiv.sumCongr (Equiv.refl (Fin 3))).symm (finSumFinEquiv.symm j)):Base.Vertex p.1 p.2)
  let f:=fun (p:Header) (v:Fin (p.1*2)⊕Fin (p.2*12+3))=>tally
    (nextIndex p.1 p.2 (Sum.elim
      (fun i=>Base.variable_ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
      (right p) v))
  have left:Computes (key header (n:=fun p=>p.1*2)) (fun z=>f z.1 (.inl z.2)):=by
    have h:=plus (ordinal header (fun p=>p.1*2)) (const _ 1)
    apply h.congr
    intro z
    let q:=finProdFinEquiv.symm z.2
    have qi: (q.2.val+2*q.1.val)=z.2.val:=congrArg Fin.val (finProdFinEquiv.apply_symm_apply z.2)
    change tally (z.2.val+1)=tally (Base.ids z.1.1 z.1.2 (Base.next (fun _=>0) (Base.variable_ q.1 q.2))).val
    rw [variable_end,qi]
  have right_:Computes (key header (n:=fun p=>p.2*12+3)) (fun z=>f z.1 (.inr z.2)):=by
    let g:=fun (p:Header) (v:Fin (p.2*12)⊕Fin 3)=>tally
      (nextIndex p.1 p.2 (Sum.elim
        (fun i=>Base.clause (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
        Base.connector v))
    have h:=apply_ header (fun p=>p.2*12) (fun _=>3) g (mul m_file (const header 12)) clause_values connector_values
    apply h.congr
    intro z
    apply congrArg (fun v:Base.Vertex z.1.1 z.1.2=>tally (nextIndex z.1.1 z.1.2 v))
    dsimp only [right,Sum.elim_inr]
    cases eq:finSumFinEquiv.symm z.2 <;>rfl
  have h:=apply_ header (fun p=>p.1*2) (fun p=>p.2*12+3) f (mul n_file (const header 2)) left right_
  apply h.congr
  intro z
  apply congrArg (fun v:Base.Vertex z.1.1 z.1.2=>tally (nextIndex z.1.1 z.1.2 v))
  change _=(finProdFinEquiv.sumCongr (finProdFinEquiv.sumCongr (Equiv.refl (Fin 3)))).symm
    (((Equiv.refl (Fin (z.1.1*2))).sumCongr finSumFinEquiv).symm (finSumFinEquiv.symm z.2))
  cases eq:finSumFinEquiv.symm z.2 <;>rfl

end Paper7.DegreeThreeHamiltonian.Initial
#print axioms Paper7.DegreeThreeHamiltonian.Initial.main_ends
