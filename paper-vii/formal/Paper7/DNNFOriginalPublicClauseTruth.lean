import Paper7.DNNFOriginalPublicLiteralTruth

/-! The generated literal scan for a real source clause gives exactly
its value under the indexed original bag assignment. This includes
opposite signs, duplicates, and empty clauses. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
open OrdinarySource DefinitionalCNF WordSimulation WordSimulation.MultiTape BooleanTree CounterCode.Stmt.Emitter

def clauseAt (start len_ b a w map_ R row : Term d) : Formula d:=
  .any len_ (let j:=Term.var (Fin.last d)
    literalAt (literalTerm start.up a.up j) b.up a.up w.up map_.up R.up row.up)

theorem original_value {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (w R row : ℕ) (r : Fin F.length)
    (k : Fin (paths s).length) (raw : List (Fin m)) (hit : bagAt s ((paths s).get k)=some raw)
    (mem : ℤ→Bool) (ready : MaskTable.Ready (prepared s F w) mem (basis s F w) R w) (active : row < R+R)
    (start len_ b aw ww bitmap rows_ rw_ : Term d) (v : Fin d→ℕ)
    (st : start.eval v=originalRow s F r.val 0) (ll : len_.eval v=(F.get r).length)
    (bb : b.eval v=bankPos s F w k.val) (aa : aw.eval v=BitStream.addressWidth m)
    (sw : ww.eval v=w) (tb : bitmap.eval v=basis s F w) (rr : rows_.eval v=R) (nn : rw_.eval v=row) :
    (clauseAt start len_ b aw ww bitmap rows_ rw_).value v mem=clauseValue (valuation (nameList raw) w row) (F.get r):=by
  let body:=literalAt (literalTerm start.up aw.up (.var (Fin.last d))) b.up aw.up ww.up bitmap.up rows_.up rw_.up
  have one (i : Fin (F.get r).length) : body.value (extend v i.val) mem=literalValue (valuation (nameList raw) w row) ((F.get r).get i):=by
    apply signed_original s F w R row r i k raw hit mem ready active
    · rw [lit_index,Term.lifted,Term.lifted,st,aa]
      simp only [Term.eval,extend,Fin.lastCases_last,originalRow,literalBase,Nat.zero_mul,Nat.add_zero]
    · exact (Term.lifted ..).trans bb
    · exact (Term.lifted ..).trans aa
    · exact (Term.lifted ..).trans sw
    · exact (Term.lifted ..).trans tb
    · exact (Term.lifted ..).trans rr
    · exact (Term.lifted ..).trans nn
  change (Formula.any len_ body).value v mem=_
  apply Bool.eq_iff_iff.mpr
  rw [Formula.any_value,clauseValue]
  simp only [List.any_eq_true,List.mem_range,ll]
  constructor
  · rintro ⟨j,h,yes⟩;let i : Fin (F.get r).length:=⟨j,h⟩
    exact ⟨(F.get r).get i,List.get_mem ..,(one i).symm.trans yes⟩
  · rintro ⟨l,member,yes⟩
    obtain ⟨i,where_⟩:=List.mem_iff_get.mp member
    exact ⟨i.val,i.isLt,(one i).trans (where_ ▸ yes)⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.ClauseScan.original_value
