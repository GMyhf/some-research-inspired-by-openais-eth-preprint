import Paper7.DegreeThreeInitialHeader

/-! Actual public signal addresses: one variable alternative edge and
one right-hand direct edge per literal position. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Initial
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints

theorem clause_signal_value {n m:ℕ} (c:Fin m) (j:Fin 3):
    (edgeIds n m (Base.clauseSignal c j)).val=
      if j=0 then Base.N n m+(n+6*c.val) else n*2+(12*c.val+2*j.val):=by
  fin_cases j
  · change Base.N n m+(n+(0+6*c.val))=Base.N n m+(n+6*c.val)
    omega
  · change n*2+(2+12*c.val)=n*2+(12*c.val+2*1)
    omega
  · change n*2+(4+12*c.val)=n*2+(12*c.val+2*2)
    omega

theorem marked:Numbers.N (key header (n:=fun p=>L p.1 p.2))
    (fun z=>((record z.1.1 z.1.2).signal z.2).val):=by
  let f:=fun (p:Header) (l:Fin p.1⊕Fin (p.2*3))=>
    tally (edgeIds p.1 p.2 (Base.signal (Sum.map id finProdFinEquiv.symm l))).val
  apply apply_ header Prod.fst (fun p=>p.2*3) f n_file
  · have cap:=(source header Prod.fst).then_ (v_file.reindex Sigma.fst)
    exact plus cap (ordinal header Prod.fst)
  · let count:=fun p:Header=>p.2*3
    let u:=key header (n:=count)
    let q:=fun z:Item count=>finProdFinEquiv.symm z.2
    have root:=source header count
    have nv:=root.then_ (n_file.reindex Sigma.fst)
    have size_:=root.then_ (v_file.reindex Sigma.fst)
    have row:Numbers.N u (fun z=>(q z).1.val):=quot (ordinal header count) (const u 3) (fun _=>by decide)
    have col:Numbers.N u (fun z=>(q z).2.val):=rem_ (ordinal header count) (const u 3) (fun _=>by decide)
    have a:=plus size_ (plus nv (mul (const u 6) row))
    have b:=plus (mul nv (const u 2)) (plus (mul (const u 12) row) (mul (const u 2) col))
    apply (chooseN (equals col (const u 0)) a b).congr
    intro z
    change tally (if decide ((q z).2.val=0) then Base.N z.1.1 z.1.2+(z.1.1+6*(q z).1.val)
      else z.1.1*2+(12*(q z).1.val+2*(q z).2.val))=
      tally (edgeIds z.1.1 z.1.2 (Base.clauseSignal (q z).1 (q z).2)).val
    rw [clause_signal_value]
    simp only [decide_eq_true_eq,show (q z).2.val=0 ↔ (q z).2=0 from (Fin.val_inj (a:=(q z).2) (b:=0))]

end Paper7.DegreeThreeHamiltonian.Initial
#print axioms Paper7.DegreeThreeHamiltonian.Initial.marked
