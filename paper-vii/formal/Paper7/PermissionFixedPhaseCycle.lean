import Paper7.PermissionFixedPhaseBytes

/-! Exact consecutive pairs of canonical variable numbers on the wrap
edges of every regular phase cycle. -/
namespace Paper7.PermissionFixedPhaseCycle
open DefinitionalCNF CNFCloning PermissionFixedPhaseCloning PermissionFixedPhaseBytes
open PermissionDiagonalOrder PermissionIndexedFile PermissionExposedWriteLoop
def successor_ (h j:ℕ):=if j=h then 0 else j+1
def pair_ (h x j:ℕ):Clause ℕ:=[(x*(h+1)+j,false),(x*(h+1)+successor_ h j,true)]
def group_ (h x:ℕ):CNF ℕ:=(List.range (h+1)).map (pair_ h x)
def cycles_ (n h:ℕ):CNF ℕ:=(List.range n).flatMap (group_ h)
theorem rotate_ (j:Fin (h+1)):(finRotate (h+1) j).val=successor_ h j.val:=by
  refine Fin.lastCases ?_ (fun i=>?_) j
  · rw [finRotate_last];simp [successor_]
  · have eq:finRotate (h+1) i.castSucc=i.succ:=finRotate_of_lt i.isLt
    rw [eq];simp only [Fin.coe_castSucc,Fin.val_succ,successor_,if_neg (Nat.ne_of_lt i.isLt)]
theorem numbers (n h:ℕ):rename (Fin.val∘spot) (links n h)=cycles_ n h:=by
  have rng (k:ℕ):List.range k=List.ofFn (fun j:Fin k=>j.val):=by
    apply List.ext_getElem (by simp);intro j _ _;simp
  simp only [rename,links,List.map_ofFn,Function.comp_def,cycles_,group_,rng,List.flatMap_def,List.map_ofFn]
  rw [List.ofFn_mul]
  apply congrArg List.flatten;apply congrArg List.ofFn;funext x
  apply congrArg List.ofFn;funext j
  have within:x.val*(h+1)+j.val<n*(h+1):=by
    have a:x.val*(h+1)+j.val<(x.val+1)*(h+1):=by rw [Nat.succ_mul];have:=j.isLt;omega
    exact a.trans_le (Nat.mul_le_mul_right _ x.isLt)
  have id_:(⟨x.val*(h+1)+j.val,within⟩:Fin (n*(h+1)))=finProdFinEquiv (x,j):=by
    apply Fin.ext;change _=j.val+(h+1)*x.val;ring
  rw [id_,Equiv.symm_apply_apply]
  change [(j.val+(h+1)*x.val,false),((finRotate (h+1) j).val+(h+1)*x.val,true)]=_
  rw [rotate_];simp [pair_,Nat.mul_comm,Nat.add_comm]
theorem core_names (F:CNF (Fin n)):number (formula F)=stamp (total F) 0 (number F)++cycles_ n (total F):=by
  change rename Fin.val (rename spot (copies F++links n (total F)))=_
  have join (c:CNF (sites n (total F))):rename Fin.val (rename spot c)=rename (Fin.val∘spot) c:=by simp [rename,List.map_map,Function.comp_def]
  rw [join,←at_copy,←numbers];exact List.map_append
theorem bytes (F:CNF (Fin n)) (w:ℕ):clauses w (formula F)=
    rows_ w (stamp (total F) 0 (number F))++rows_ w (cycles_ n (total F)):=by
  rw [numeric_,core_names];exact List.flatMap_append
#print axioms bytes
end Paper7.PermissionFixedPhaseCycle
