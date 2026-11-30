import Paper7.DegreeThreeInitialExtra
import Paper7.DegreeThreeInitialMain
import Paper7.DegreeThreeInitialSignals

/-! One actual ordinary initializer emits the whole base physical file
from just n and m. Every vertex, edge and signal address is computed. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Initial
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers MainUniform.SumDispatch
open PermissionBridgeOrdinary
attribute [local irreducible] Computes Prints
attribute [local irreducible] Base.next

theorem starts:Numbers.N (key header (n:=fun p=>M p.1 p.2))
    (fun z=>((record z.1.1 z.1.2).src z.2).val):=by
  let f:=fun (p:Header) (e:Fin (Base.N p.1 p.2)⊕Fin (p.1+p.2*6))=>
    tally (Base.ids p.1 p.2 ((Base.graph p.1 p.2).src
      (Sum.map (Base.ids p.1 p.2).symm (extraIds p.1 p.2).symm e))).val
  have left:Computes (key header (n:=fun p=>Base.N p.1 p.2)) (fun z=>f z.1 (.inl z.2)):=by
    apply (ordinal header (fun p=>Base.N p.1 p.2)).congr
    intro z
    change tally z.2.val=tally (Base.ids z.1.1 z.1.2 ((Base.ids z.1.1 z.1.2).symm z.2)).val
    rw [Equiv.apply_symm_apply]
  exact apply_ header (fun p=>Base.N p.1 p.2) (fun p=>p.1+p.2*6) f v_file left extra_starts

theorem ends:Numbers.N (key header (n:=fun p=>M p.1 p.2))
    (fun z=>((record z.1.1 z.1.2).dst z.2).val):=by
  let f:=fun (p:Header) (e:Fin (Base.N p.1 p.2)⊕Fin (p.1+p.2*6))=>
    tally (Base.ids p.1 p.2 ((Base.graph p.1 p.2).dst
      (Sum.map (Base.ids p.1 p.2).symm (extraIds p.1 p.2).symm e))).val
  exact apply_ header (fun p=>Base.N p.1 p.2) (fun p=>p.1+p.2*6) f v_file main_ends extra_ends

theorem original:Computes header (fun p=>(record p.1 p.2).raw):=
  PhysicalGraph.write (s:=header) (fun p:Header=>record p.1 p.2) v_file e_file l_file
    (constant _ [true]).computes starts ends marked

end Paper7.DegreeThreeHamiltonian.Initial
#print axioms Paper7.DegreeThreeHamiltonian.Initial.original
