import Paper7.AlgebraPermissionExposedSourceOrdinal
import Paper7.AlgebraPermissionTransferGridSearch
import Paper7.CircuitLanguageResidueSlices

/-! Recover h from the original unsigned clause header and the actual
number of file bytes. The unique matching iteration executes its
continuation, so no occurrence dimension is preloaded for interpolation. -/
namespace Paper7.PermissionExposedOccurrenceCounter
open DefinitionalCNF CNFCloning PermissionIndexedFile PermissionExposedSourceOrdinal
  WordSimulation.MultiTape CounterCode.Stmt.Emitter
def bytes (B M h:Term d):=((((Term.constant 3).times B).plus (.constant 1)).plus M).plus (h.times (B.plus (.constant 2)))
def select_ (B M L:Term d) (A:Family (d+1)):Family d:=
  .each (L.plus (.constant 1)) (.branch (bytes B.up M.up (CircuitLanguages.Preparation.ResidueSlices.index d)) L.up A .empty)
theorem value (B M h:Term d) (v:Fin d→ℕ):
    (bytes B M h).eval v=3*B.eval v+1+M.eval v+h.eval v*(B.eval v+2):=by
  simp only [bytes,Term.plus,Term.times_value,Term.eval,Bin.eval]

theorem picked {n:ℕ} (F:CNF (Fin n)) (B M L:Term d) (A:Family (d+1)) (v:Fin d→ℕ)
    (bb:B.eval v=width n F.length) (mm:M.eval v=F.length) (ll:L.eval v=(write F).length):
    (select_ B M L A).rows v=A.rows (extend v (Fintype.card (Position F))):=by
  let H:=Fintype.card (Position F);let b:=B.eval v;let m:=M.eval v;let l:=L.eval v
  have unique_ (t:ℕ):3*b+1+m+t*(b+2)=l ↔ t=H:=by
    dsimp only [b,m,l,H];rw [bb,mm,ll,eq_comm];exact total_from_file F t
  have bound:H≤l:=by
    have hi:=Nat.le_mul_of_pos_right H (by omega:0<b+2)
    have eq:3*b+1+m+H*(b+2)=l:=(unique_ H).mpr rfl
    omega
  simp only [select_,Family.rows,value,Term.lifted,Term.plus,Term.eval,Bin.eval,
    CircuitLanguages.Preparation.ResidueSlices.index,extend,Fin.lastCases_last]
  change (List.range (l+1)).flatMap (fun t=>if 3*b+1+m+t*(b+2)=l then A.rows (extend v t) else [])=A.rows (extend v H)
  rw [←PermissionTransferGridSearch.one (List.range (l+1)) H (fun t=>A.rows (extend v t)) (List.nodup_range) (List.mem_range.mpr (by omega))]
  apply List.flatMap_congr;intro t _
  by_cases h:t=H
  · rw [if_pos h,if_pos ((unique_ t).mpr h)]
  · rw [if_neg h,if_neg (fun e=>h ((unique_ t).mp e))]

#print axioms picked
end Paper7.PermissionExposedOccurrenceCounter
