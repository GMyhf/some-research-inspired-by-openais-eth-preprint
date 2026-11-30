import Paper7.WilliamsIKWReconstructInput

noncomputable section
namespace Paper7.WilliamsIKW.Reconstruction
open MainUniform MainUniform.Numbers MainUniform.SumDispatch MainUniform.SparseLogic
open NativeDfsControl NativeDfsControl.Files
namespace Guess
theorem value_at {α:Type} {s:α→Word} (a:α→Guess) (v:(x:α)→Fin (R (a x)).m→Bool)
    (data_:Computes s (fun x=>List.ofFn (a x).tab)) (address:Computes s (fun x=>List.ofFn (v x))):
    Computes s (fun x=>[(a x).function (v x)]):=by
  let ask:=fun x:α=>(⟨(R (a x)).m,(a x).tab,v x⟩:WilliamsLex.Lookup)
  exact (data_.both address).then_ (WilliamsLex.Lookup.read_.reindex ask)
theorem query_bit:Test file (fun a=>a.function a.r.x=true):=by
  apply (value_at id (fun a=>a.r.x) table query).congr
  intro a;congr 1;apply Bool.eq_iff_iff.mpr;rw [yes];rfl
theorem anchor_rows:Test file (fun a=>∀j:Fin (R a).h,a.function ((R a).anchor j)=(R a).label j):=by
  let n:=fun a:Guess=>(R a).h;let t:=key file (n:=n);let root:=source file n
  let rows_:=fun (v:Item n) (j:Fin (n v.1))=>(R v.1).row j
  let ix:=fun v:Item n=>(⟨v.2.val,by simpa only [List.length_ofFn] using v.2.isLt⟩:Fin (List.ofFn (rows_ v)).length)
  have row:Computes t (fun v=>(R v.1).row v.2):=by
    apply (Records.get_ t (fun v=>List.ofFn (rows_ v)) ix (root.then_ (anchors.reindex Sigma.fst)) (ordinal file n)).congr
    intro v;simp only [ix,rows_,List.getElem_ofFn]
  have addr:Computes t (fun v=>List.ofFn ((R v.1).anchor v.2)):=row.first
  have tag:Computes t (fun v=>[(R v.1).label v.2]):=row.second
  have data_:Computes t (fun v=>List.ofFn v.1.tab):=root.then_ (table.reindex Sigma.fst)
  have bit:=value_at Sigma.fst (fun v:Item n=>(R v.1).anchor v.2) data_ addr
  have same:Test t (fun v=>v.1.function ((R v.1).anchor v.2)=(R v.1).label v.2):=by
    apply (MeasurementVector.equal_ bit tag).congr;intro v;congr 1;apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,yes,List.cons.injEq,and_true]
  exact all (s:=file) h_ (fun a j=>a.function ((R a).anchor j)=(R a).label j) same
end Guess
end Paper7.WilliamsIKW.Reconstruction
#print axioms Paper7.WilliamsIKW.Reconstruction.Guess.anchor_rows
