import Paper7.GlobalParityVisitedSplice
import Paper7.GlobalParityFlattenPositions

/-! A nested traversal emits one verified block per physical source
position, in the original position order. This preserves the complete
list even when some genuine source blocks emit no link. -/
namespace Paper7.GlobalParityVisitPositions
open WordSimulation.MultiTape.CounterCode.Stmt.Emitter GlobalParityPublicBlocks GlobalParityWeightedPositions
open GlobalParityClauseBlocks GlobalParityClauseIndex GlobalParityFlattenPositions
open DefinitionalCNF PermissionDiagonalOrder
theorem checked (F:CNF V) (ids:V→ℕ) (m:ℕ→Bool) (P:Blocks Item k) (v:Fin k→ℕ)
    (data:P.denote (value_ m) v=List.ofFn (atom F ids))
    (f:∀{e},(Fin k→Fin e)→Item e→Blocks Cl e) (r:Fin (total F)→CNF ℕ)
    (leaf:∀{e} (i:Fin k→Fin e) (x:Item e) (u:Fin e→ℕ) (j:Fin (total F)),
      u∘i=v→value_ m x u=atom F ids j→(f i x).denote (clauseValue m) u=r j):
    (GlobalParityScopedBlocks.splice f P id).denote (clauseValue m) v=(List.ofFn r).flatten:=by
  let g:ℕ×(ℕ×Bool)→CNF ℕ:=fun x=>if h:x.1<total F then r ⟨x.1,h⟩ else []
  let good:ℕ×(ℕ×Bool)→Prop:=fun p=>∃j:Fin (total F),p=atom F ids j
  have all_:∀x∈P.denote (value_ m) v,good x:=by rw [data];intro x hx;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx;exact ⟨j,rfl⟩
  have fixed_ (j:Fin (total F)):g (atom F ids j)=r j:=by
    change (if h:j.val<total F then r ⟨j.val,h⟩ else [])=r j;rw [dif_pos j.isLt]
  rw [GlobalParityVisitedSplice.checked (value_ m) (clauseValue m) f g good P id v v rfl all_,data]
  · rw [List.ofFn_eq_map,List.flatMap_map,List.ofFn_eq_map]
    change (List.finRange _).flatMap (fun j=>g (atom F ids j))=(List.finRange _).flatMap r
    apply List.flatMap_congr;intro i _;exact fixed_ i
  · intro e i x u env yes
    obtain ⟨j,eq⟩:=yes
    rw [leaf i x u j env eq,eq,fixed_]
#print axioms checked
end Paper7.GlobalParityVisitPositions

