import Paper7.AlgebraPermissionFileAddress
import Paper7.AlgebraPermissionFileBounds

/-! Read any positive or negative permission sign from one public
absolute bit address of the immutable CNF, independent of all its signs. -/
namespace Paper7.PermissionFilePins
open DefinitionalCNF CNFCloning OrdinaryPermissions FixedClause PinOwners HCPermissions HCSwitch
  PermissionIndexedFile PermissionFileAddress PermissionFileBounds
open scoped Classical
noncomputable section

variable {V I:Type} [Fintype V] [Fintype I]
theorem sourceSign (F:CNF V)(q:I→V)(w seed data:I→Bool)(i:I):
    let A:=add F q w seed
    let z:=atPos A data
    let p:=original_pin F q w seed z i
    (graph A z)[p.1][p.2].2=data i:=by
  let A:=add F q w seed;let c:=pin F q w seed i
  have fn:unary (A.get c)=some i:=(located F q w seed i c).mpr rfl
  have len:(A.get c).length=1:=unary_length _ _ fn
  let j:Fin (A.get c).length:=⟨0,by omega⟩
  let old:=oldClause F q w seed (atPos A data) c
  have ci:c.val<(graph A (atPos A data)).length:=old.isLt
  have length_:((graph A (atPos A data))[c.val]'ci).length=1:=(old_length F q w seed (atPos A data) c).trans len
  have inside:0<((graph A (atPos A data))[c.val]'ci).length:=by omega
  change (((graph A (atPos A data))[c.val]'ci)[0]'inside).2=data i
  let z:=atPos A data
  have ri:c.val<(sourceAt A z).length:=by simpa only [sourceAt,List.length_ofFn] using c.isLt
  have rr:((graph A z)[c.val]'ci)=List.ofFn (fun j':Fin (A.get c).length=>(OccurrenceCycle.name A ⟨c,j'⟩,z ⟨c,j'⟩)):=
    (List.getElem_append_left ri).trans (List.getElem_ofFn ri)
  have val:=congrArg Prod.snd (List.getElem_of_eq rr inside)
  refine val.trans ?_
  simp only [List.getElem_ofFn]
  change HCPermissions.shade data (A.get c) ((A.get c).get j)=data i
  rw [PinOwners.shade_at,fn];rfl

def static (F:CNF V)(q:I→V)(w seed:I→Bool)(i:I):ℕ:=
  let A:=add F q w seed
  let g:=graph A (atPos A (fun _=>true))
  address (Fintype.card (OccurrenceCycle.Copy A)) (g.map List.length) (pin F q w seed i).val 0

theorem generic (F:CNF V)(q:I→V)(w seed data:I→Bool)(i:I):
    let A:=add F q w seed
    (file (graph A (atPos A data)))[static F q w seed i]?=some (data i):=by
  let A:=add F q w seed
  let z:=atPos A data
  let p:=original_pin F q w seed z i
  have law:=PermissionFileAddress.original (graph A z) p
  have sign:(graph A z)[p.1][p.2].2=data i:=sourceSign F q w seed data i
  have rows:(graph A z).map List.length=(graph A (atPos A (fun _=>true))).map List.length:=by
    have eq:=congrArg (List.map List.length) (FixedClause.fixed A z (atPos A (fun _=>true)))
    simpa only [incidences,List.map_map,Function.comp_def,List.length_map] using eq
  rw [rows,sign] at law;exact law

variable {N K:ℕ}(root:Fin N)
abbrev Input (N K:ℕ):=HCPermissions.P (K:=K) (loopless N)
def location (i:Input N K):ℕ:=
  let G:=loopless N
  static (HamiltonianPorts.formula G root) (mark G root) wanted
    (bits (fun _=>true) (fun _ _=>true)) i

theorem read_all (data:Input N K→Bool)(i:Input N K):
    (file (PhysicalCells.F root data))[location root i]?=some (data i):=
  generic (HamiltonianPorts.formula (loopless N) root) (mark (loopless N) root) wanted
    (bits (fun _=>true) (fun _ _=>true)) data i

theorem bounded (data:Input N K→Bool)(i:Input N K):location root i<(file (PhysicalCells.F root data)).length:=by
  by_contra! h
  exact Option.noConfusion ((read_all root data i).symm.trans (List.getElem?_eq_none h))

theorem distinct:Function.Injective (location (K:=K) root):=by
  intro i j eq
  by_contra ne
  let a:Input N K→Bool:=fun u=>decide (u=i)
  have hi:=read_all root a i;have hj:=read_all root a j
  rw [eq] at hi
  have both:=Option.some.inj (hi.symm.trans hj)
  simp [a,Ne.symm ne] at both

#print axioms sourceSign
#print axioms read_all
#print axioms bounded
end
end Paper7.PermissionFilePins
