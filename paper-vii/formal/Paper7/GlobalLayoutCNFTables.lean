import Paper7.GlobalLayoutCNFDirect
import Paper7.GlobalLayoutCNFPortOrder

/-! On the actual numbered incidence words, the three printed tables
are exactly the original source tensors. This checks the whole local
functions, not just the final model count. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFTables
open CNFPorts CNFGraph CNFLocal NativeDfsNetwork.PortWords SourceFormula CNFCloning
open NativeDfsLeaf NativeNetwork SourceHost PermissionDiagonalOrder
open scoped BigOperators Classical

variable (p:Form)
def spin (σ:Fin (all_ p)→Bool):E p→Bool:=σ∘(named p).symm
def net (R:Type) [CommRing R]:Net R:=fromPorts (vertex p∘edge p) (column p∘edge p)
    (fun v bs=>(CNFDirect.left p v bs:R)) (fun _ bs=>(copies bs:R))
def sourceNet (R:Type) [CommRing R]:Net R:=subdivide (sideOwner p.val.F) (physicalTable p.val.F (fun _ _=>(1:R)))

theorem variableBits (v:Fin p.val.n) (σ:Fin (all_ p)→Bool) (b:Bool):
    let ys:=word (vertex p∘edge p) (rowId p (.inl v)) σ
    ys=List.replicate ys.length b ↔ ∀e:Fiber p.val.F v,spin p σ (e.val,false)=b:=by
  dsimp only;rw [allBits];constructor
  · intro ok e
    apply ok ((named p).symm (e.val,false))
    change rowId p (sideOwner p.val.F (named p ((named p).symm (e.val,false))))=_
    rw [Equiv.apply_symm_apply];exact congrArg (rowId p) (congrArg Sum.inl e.property)
  · intro ok i hi
    have h:sideOwner p.val.F (named p i)=.inl v:=finSumFinEquiv.injective hi
    have lift:=((PermissionUniversalAugmentedDegree.variableSide p.val.F v).surjective ⟨named p i,h⟩)
    obtain ⟨e,eq⟩:=lift
    have idx:(e.val,false)=named p i:=congrArg Subtype.val eq
    have res:=ok e;unfold spin at res;simp only [Function.comp_apply,idx,Equiv.symm_apply_apply] at res;exact res

theorem colBits (q:Position p.val.F) (σ:Fin (all_ p)→Bool) (b:Bool):
    let ys:=word (column p∘edge p) (numbering p.val.F q) σ
    ys=List.replicate ys.length b ↔ spin p σ (q,false)=b ∧ spin p σ (q,true)=b:=by
  dsimp only;rw [allBits];constructor
  · intro ok
    have one (t:Bool):spin p σ (q,t)=b:=by
      apply ok ((named p).symm (q,t))
      change numbering p.val.F (named p ((named p).symm (q,t))).1=_
      rw [Equiv.apply_symm_apply]
    exact ⟨one false,one true⟩
  · intro ok i hi
    have fst:(named p i).1=q:=(numbering p.val.F).injective hi
    have h:(q,(named p i).2)=named p i:=Prod.ext fst.symm rfl
    have both:∀t,spin p σ (q,t)=b:=fun t=>by cases t;exact ok.1;exact ok.2
    have got:=both (named p i).2
    simpa only [spin,Function.comp_apply,h,Equiv.symm_apply_apply] using got

variable (R:Type) [CommRing R]
theorem variableTable (v:Fin p.val.n) (σ:Fin (all_ p)→Bool):
    (net p R).lval (rowId p (.inl v)) σ=(sourceNet p R).lval (.inl v) (spin p σ):=by
  let ys:=word (vertex p∘edge p) (rowId p (.inl v)) σ
  change (CNFDirect.left p (Fin.castAdd p.val.m v) (portTable _ _ _):R)=_
  rw [port_table,CNFDirect.left,Fin.addCases_left]
  change (copies ys:R)=WireCopies.table (owner p.val.F) (fun _ _=>(1:R)) v (fun e=>spin p σ (e.val,false))
  unfold copies WireCopies.table
  rw [Fintype.sum_bool]
  simp only [variableBits p v σ,Nat.cast_add,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,ys]
  ac_rfl

theorem columnTable (q:Position p.val.F) (σ:Fin (all_ p)→Bool):
    (net p R).rval (numbering p.val.F q) σ=(sourceNet p R).rval q (spin p σ):=by
  change (copies (portTable _ _ _):R)=if spin p σ (q,false)=spin p σ (q,true) then 1 else 0
  rw [port_table,copies]
  simp only [colBits p q σ]
  cases a:spin p σ (q,false) <;>cases b:spin p σ (q,true) <;>simp

theorem mismatch {k:ℕ} (bs signs:Fin k→Bool):
    (List.ofFn (fun j=>if signs j then bs j else !(bs j))).any id=true ↔ bs≠fun j=> !(signs j):=by
  rw [List.any_eq_true];simp only [List.mem_ofFn]
  constructor
  · rintro ⟨y,⟨j,rfl⟩,yes_⟩ same
    have eq:=congrFun same j
    cases h:signs j <;>simp [h] at eq yes_ <;>simp_all
  · intro bad;by_contra none
    apply bad;funext j
    have absent:¬(if signs j then bs j else !(bs j))=true:=fun h=>none ⟨_,⟨j,rfl⟩,h⟩
    cases h:signs j <;>cases z:bs j <;>simp_all

theorem clauseTable (c:Fin p.val.m) (σ:Fin (all_ p)→Bool):
    (net p R).lval (rowId p (.inr c)) σ=(sourceNet p R).lval (.inr c) (spin p σ):=by
  let bits:=fun j:Fin (p.val.F[c].length)=>spin p σ (⟨c,j⟩,true)
  let signs:=fun j:Fin (p.val.F[c].length)=>p.val.F[c][j].2
  have miss:failWord ⟨p,c⟩=List.ofFn (fun j=> !(signs j)):=(List.ofFn_getElem_eq_map (p.val.F[c]) (fun l=> !l.2)).symm
  change (CNFDirect.left p (Fin.natAdd p.val.n c) (portTable _ _ _):R)=_
  rw [CNFDirect.left,Fin.addCases_right,port_table,clauseWord]
  change ((if List.ofFn bits=failWord ⟨p,c⟩ then 0 else 1:ℕ):R)=if (List.ofFn (fun j=>if signs j then bits j else !(bits j))).any id then 1 else 0
  rw [miss]
  simp only [List.ofFn_inj,mismatch,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,ite_not]

end Paper7.GlobalLayout.CNFTables
#print axioms Paper7.GlobalLayout.CNFTables.variableTable
#print axioms Paper7.GlobalLayout.CNFTables.clauseTable
#print axioms Paper7.GlobalLayout.CNFTables.columnTable
