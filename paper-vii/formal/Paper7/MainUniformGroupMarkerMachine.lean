import Paper7.MainUniformGroupFactorMachine
import Paper7.MainUniformGroupCorrect

/-! The branch for a local assignment uses its exact global bit to select
the original marker. Non-owned coordinates and rejected rows are explicit
constant polynomials. -/
noncomputable section
namespace Paper7.MainUniform.GroupTerms.Work
open Postfix JetCompilation JetTerms Scope RowTerm TupleScan
open NativeDfsControl NativeDfsControl.Files Numbers

abbrev VarSlot:=Σp:Work,Fin p.c.V
def varSrc (z:VarSlot):Word:=pair z.1.file (tally z.2.val)
theorem varCtx:Computes varSrc (file∘Sigma.fst):=(copy varSrc).computes.first
theorem varIx:N varSrc (fun z=>z.2.val):=(copy varSrc).computes.second
theorem varIn:Computes varSrc (fun z=>[decide (z.2∈z.1.a.global)]):=
  FilterRank.bit_ varSrc (fun z=>z.1.c.V) (fun z v=>decide (v∈z.1.a.global)) (fun z=>z.2) (varCtx.then_ (global_.reindex Sigma.fst)) varIx
theorem port_:Computes varSrc (fun z=>(z.1.d.marker z.2 (decide (z.2∈z.1.a.global))).file):=by
  let v:=fun z:VarSlot=>List.ofFn z.1.d.ports
  let ix:=fun z:VarSlot=>(⟨z.2.val,by simpa only [v,List.length_ofFn] using z.2.isLt⟩:Fin (v z).length)
  have data:Computes varSrc (fun z=>z.1.d.ports z.2):=
    (Records.get_ varSrc v ix varCtx.second.first.second.second varIx).congr (fun z=>by simp only [v,ix,List.getElem_ofFn])
  apply (Loops.choose varIn data.second data.first).congr;intro z
  by_cases h:z.2∈z.1.a.global <;>simp [h]
theorem marker_:Computes varSrc (fun z=>(z.1.marker z.2).file):=by
  let r:=fun z:VarSlot=>(⟨z.1.a,z.2⟩:Candidate.Col)
  have asked:Computes varSrc (Candidate.row∘r):=(varCtx.then_ (candidate.reindex Sigma.fst)).both varIx
  have pick:Computes varSrc (fun z=>[decide (z.1.c.vgroup z.2 z.1.a.q.p.t=z.1.a.g)]):=
    (equals (asked.then_ (Candidate.gid.reindex r)) (varCtx.then_ (gid.reindex Sigma.fst))).congr (fun z=>by simp only [Fin.val_inj];rfl)
  have n:=varCtx.then_ (orders.reindex Sigma.fst);have w:=varCtx.then_ (bits.reindex Sigma.fst)
  have term:=embed_ (fun z:VarSlot=>z.1.d.marker z.2 (decide (z.2∈z.1.a.global))) n w (fun z=>Nat.zero_lt_two.trans_le z.1.width) port_
  apply (JetTerms.choose pick term (varCtx.then_ (unit_.reindex Sigma.fst))).congr
  intro z;simp only [marker,decide_eq_true_eq]

theorem computed:Computes file (fun p=>p.term_.file):=by
  have vars:=Postfix.fold_ file (fun p=>p.d.J) (fun p=>p.c.V) (fun _=>true) unit marker (prim 0) (constant file [true]).computes unit_ marker_
  have facs:=Postfix.fold_ file (fun p=>p.d.J) (fun p=>p.c.F) (fun _=>true) unit owned (prim 1) (constant file [true]).computes unit_ owned_
  have product:=Postfix.binary_ file (fun p=>p.d.J) (fun _=>true) _ _ (constant file [true]).computes vars facs
  exact JetTerms.choose (candidate.then_ (Candidate.used_.reindex a)) product zero_
end Paper7.MainUniform.GroupTerms.Work
#print axioms Paper7.MainUniform.GroupTerms.Work.computed
