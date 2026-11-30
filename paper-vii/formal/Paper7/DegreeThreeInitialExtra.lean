import Paper7.DegreeThreeInitialHeader
import Paper7.DegreeThreeBasePorts

/-! Ordinary evaluation of all extra-edge endpoints, by actual interval
dispatch, division by six and fixed literal endpoint tables. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Initial
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints

theorem extra_values (side:Bool):
    Numbers.N (key header (n:=fun p=>p.1+p.2*6))
      (fun z=>(Base.ids z.1.1 z.1.2 (Base.extraPort ((extraIds z.1.1 z.1.2).symm z.2,side))).val):=by
  let f:=fun (p:Header) (e:Fin p.1⊕Fin (p.2*6))=>
    tally (Base.ids p.1 p.2 (Base.extraPort (Sum.map id finProdFinEquiv.symm e,side))).val
  apply apply_ header Prod.fst (fun p=>p.2*6) f n_file
  · let u:=key header (n:=Prod.fst)
    have h:=plus (mul (ordinal header Prod.fst) (const u 2)) (const u (if side then 1 else 0))
    apply h.congr
    intro z
    change tally (z.2.val*2+(if side then 1 else 0))=
      tally (Base.ids z.1.1 z.1.2 (Base.variable_ z.2 (if side then 1 else 0))).val
    rw [Base.id_variable]
    cases side <;>simp [Nat.add_comm,Nat.mul_comm]
  · let count:=fun p:Header=>p.2*6
    let u:=key header (n:=count)
    let q:=fun z:Item count=>finProdFinEquiv.symm z.2
    have root:=source header count
    have nv:=root.then_ (n_file.reindex Sigma.fst)
    have row:Numbers.N u (fun z=>(q z).1.val):=quot (ordinal header count) (const u 6) (fun _=>by decide)
    have col:Numbers.N u (fun z=>(q z).2.val):=rem_ (ordinal header count) (const u 6) (fun _=>by decide)
    have entry:=lookup (fun i:Fin 6=>(Base.altPort (i,side)).val) (fun z=>(q z).2) col
    have h:=plus (mul nv (const u 2)) (plus (mul row (const u 12)) entry)
    apply h.congr
    intro z
    change tally (z.1.1*2+((q z).1.val*12+(Base.altPort ((q z).2,side)).val))=
      tally (Base.ids z.1.1 z.1.2 (Base.clause (q z).1 (Base.altPort ((q z).2,side)))).val
    rw [Base.id_clause]
    congr 1
    omega

theorem extra_starts:Numbers.N (key header (n:=fun p=>p.1+p.2*6))
    (fun z=>(Base.ids z.1.1 z.1.2 (Base.extraSource ((extraIds z.1.1 z.1.2).symm z.2))).val):=by
  apply (extra_values false).congr
  intro z;dsimp only;rw [Base.port_source]

theorem extra_ends:Numbers.N (key header (n:=fun p=>p.1+p.2*6))
    (fun z=>(Base.ids z.1.1 z.1.2 (Base.extraTarget ((extraIds z.1.1 z.1.2).symm z.2))).val):=by
  apply (extra_values true).congr
  intro z;dsimp only;rw [Base.port_target]

end Paper7.DegreeThreeHamiltonian.Initial
#print axioms Paper7.DegreeThreeHamiltonian.Initial.extra_values
