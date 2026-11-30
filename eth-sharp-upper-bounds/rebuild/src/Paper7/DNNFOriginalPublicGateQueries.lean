import Paper7.DNNFOriginalPublicGateOperands

/-! Bounded existential and universal operand loops preserve the
source compiler's typed finite-index meaning, even at width zero. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
open OrdinarySource BitStream DefinitionalCNF WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula
open SourceTape SourceTape.BagSource OrdinaryFile.Writer Origins.Operand

def last (d : ℕ):Term (d+1):=.var (Fin.last d)
theorem last_value (v : Fin d→ℕ) (j : ℕ):(last d).eval (extend v j)=j:=by simp [last,Term.eval,extend]

theorem some_fin (n : Term d) (body : Formula (d+1)) (v : Fin d→ℕ) (mem : ℤ→Bool) (dst k : ℕ) (f : Fin k→Bool)
    (len:n.eval v=k) (all_:∀i : Fin k,body.Yields (extend v i.val) mem dst (f i)):
    (Formula.any n body).Yields v mem dst ((List.finRange k).any f):=by
  refine ⟨(any_safe ..).mpr (fun j h=>(all_ ⟨j,h.trans_eq len⟩).1),?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [any_value,List.any_eq_true,List.mem_range,List.mem_finRange,true_and,len]
  constructor
  · rintro ⟨j,h,b⟩
    exact ⟨⟨j,h⟩,(all_ ⟨j,h⟩).2.symm.trans b⟩
  · rintro ⟨i,b⟩
    exact ⟨i.val,i.isLt,(all_ i).2.trans b⟩

theorem every_fin (n : Term d) (body : Formula (d+1)) (v : Fin d→ℕ) (mem : ℤ→Bool) (dst k : ℕ) (f : Fin k→Bool)
    (len:n.eval v=k) (all_:∀i : Fin k,body.Yields (extend v i.val) mem dst (f i)):
    (ClauseScan.every n body).Yields v mem dst (decide (∀i,f i=true)):=by
  have inv:=some_fin n (ClauseScan.negate body) v mem dst k (fun i=>!(f i)) len (fun i=>
    binary_results (fun b _=>!b) _ _ (all_ i) (fixed_yields false (extend v i.val) mem dst))
  have all:=binary_results (fun b _=>!b) _ _ inv (fixed_yields false v mem dst)
  refine ⟨all.1,all.2.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false]

theorem size_bounds {P : RecordPlan Bool a w} (data:Data q P mem):
    P.layout.count<q.bound ∧ 2^w<q.bound ∧ w<q.bound ∧ a<q.bound ∧ P.layout.count*2^w*5<q.bound:=by
  have h:=data.size
  rw [data.nodes,data.width,data.masks,data.arity] at h
  have positive : 0 < 2^w:=Nat.two_pow_pos w
  omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.every_fin
