import Paper7.PermissionOrderedClonePaths

/-! Give every original literal its chronological occurrence name.
The root/anchor pair introduces no extra accepting assignments,
including for declarations unused in the original formula. -/
namespace Paper7.PermissionOrderedCloneFormula
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionOrderedClonePaths
open scoped Classical
variable {n:ℕ} (F:CNF (Fin n))
def owner_ (i:Fin (total F)):=owner F ((numbering F).symm i)
def copies:CNF (Site n (total F)):=List.ofFn (fun i:Fin F.length=>List.ofFn (fun j:Fin F[i].length=>
  (leaf (numbering F ⟨i,j⟩),F[i][j].2)))
def core:=copies F++cycles (owner_ F)
def order (n h:ℕ):Site n h≃Fin (n+(n+h)):=((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv
def formula:CNF (Fin (n+(n+total F))):=rename (order n (total F)) (core F)
theorem erase_:rename (origin (owner_ F)) (copies F)=F:=by
  have back (p:Position F):origin (owner_ F) (leaf (numbering F p))=owner F p:=by
    change owner F ((numbering F).symm ((numbering F) p))=_;rw [Equiv.symm_apply_apply]
  simp only [rename,copies,List.map_ofFn,Function.comp_def,back,owner,Prod.mk.eta];simp
theorem rows {y:Fin n→Bool}:Holds (copies F) (y∘origin (owner_ F)) ↔ Holds F y:=by
  rw [←holds_rename,erase_]
def models:{z:Site n (total F)→Bool // Holds (core F) z}≃{x:Fin n→Bool // Holds F x} where
  toFun z:=⟨z.val∘root_,by
    obtain ⟨l,r⟩:=(holds_append ..).mp z.property
    have eq:z.val=(z.val∘root_)∘origin (owner_ F):=funext (ordered _ _ r)
    exact (rows F).mp (eq ▸ l)⟩
  invFun x:=⟨x.val∘origin (owner_ F),(holds_append ..).mpr ⟨(rows F).mpr x.property,uniform (owner_ F) x.val⟩⟩
  left_inv z:=by apply Subtype.ext;funext p;exact (ordered _ _ ((holds_append ..).mp z.property).2 p).symm
  right_inv _:=rfl
def numericModels:{z:Fin (n+(n+total F))→Bool // Holds (formula F) z}≃{x:Fin n→Bool // Holds F x}:=
  let e:=order n (total F)
  (Equiv.subtypeEquiv (e.symm.arrowCongr (Equiv.refl Bool)) (fun _=>holds_rename ..)).trans (models F)
theorem count_:Fintype.card {z:Fin (n+(n+total F))→Bool // Holds (formula F) z}=Fintype.card {x:Fin n→Bool // Holds F x}:=
  Fintype.card_congr (numericModels F)

theorem width_ (three:∀C∈F,C.length≤3):∀C∈formula F,C.length≤3:=by
  intro C member
  obtain ⟨D,hd,rfl⟩:=List.mem_map.mp member
  rw [List.length_map]
  rcases List.mem_append.mp hd with old|cyc
  · obtain ⟨c,rfl⟩:=List.mem_ofFn.mp old;simpa using three F[c] (List.getElem_mem ..)
  · rcases List.mem_append.mp cyc with first|close
    · rcases List.mem_append.mp first with a|b <;> obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ‹_› <;> exact (by decide:2≤3)
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp close;exact (by decide:2≤3)
theorem count_rows:(formula F).length=F.length+n+total F+n:=by
  simp [formula,core,rename,cycles,starts,moves,closes,copies];omega

#print axioms count_
#print axioms width_
end Paper7.PermissionOrderedCloneFormula
