import Paper7.MainUniformScopePacking

/-! One polynomial-time file reader computes an occurrence's joint
word code and rank and the integer stored in any copy cell. It
works directly on the raw occurrence columns and computed word bank. -/
noncomputable section
namespace Paper7.MainUniform.Scope
open NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators
namespace Source
theorem position_sum (c:Source) (i:Fin c.I):c.position i=
     ∑j:Fin c.I,if j.val < i.val ∧ c.labelID j=c.labelID i then 1 else 0:=by
  simp only [position,earlier,Finset.sum_boole,Nat.cast_id]
end Source
namespace Input
variable {α:Type} (s:α→Word) (C:α→Input) (raw:Computes s (fun x=>(C x).job))
include raw
theorem label_id (i:(x:α)→Fin (C x).I) (index:N s (fun x=>(i x).val)):N s (fun x=>((C x).labelID (i x)).val):=by
  have data_:Computes s (fun x=>(C x).file):=raw.first
  have words:=words_ s C data_
  let u:=fun x=>finSumFinEquiv (.inl ((C x).var (i x)):Fin (C x).V⊕Fin (C x).F)
  let v:=fun x=>finSumFinEquiv (.inr ((C x).fac (i x)):Fin (C x).V⊕Fin (C x).F)
  have ua:N s (fun x=>(u x).val):=var_ s C data_ i index
  have va:N s (fun x=>(v x).val):=plus (arg s C data_ 0) (fac_ s C data_ i index)
  let code (k:(x:α)→Fin ((C x).V+(C x).F)) (n:N s (fun x=>(k x).val)):N s (fun x=>((C x).db.labels (k x)).val):=by
    let data:=Table.lookup s (fun x=>(C x).db) (fun x a=>some ((C x).db.labels a)) k raw.second words n
    exact (minus data (const s 1)).congr (fun x=>by simp [Table.optionCode])
  exact plus (code v va) (mul words (code u ua))

theorem position_ (i:(x:α)→Fin (C x).I) (index:N s (fun x=>(i x).val)):N s (fun x=>(C x).position (i x)):=by
  let row:=fun q:Σx,Fin (C x).I=>pair (s q.1) (tally q.2.val)
  have ctx:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have actual:=ctx.then_ (raw.reindex Sigma.fst)
  have left:=label_id row (C∘Sigma.fst) actual Sigma.snd (copy row).computes.second
  have right:=ctx.then_ ((label_id s C raw i index).reindex Sigma.fst)
  have eq_:=equals left right
  have lt_:=Numbers.lt_ (copy row).computes.second (ctx.then_ (index.reindex Sigma.fst))
  have flags:=chooseN lt_ (chooseN eq_ (const row 1) (const row 0)) (const row 0)
  let f:=fun (x:α) (j:Fin (C x).I)=>if j.val<(i x).val ∧ (C x).labelID j=(C x).labelID (i x) then 1 else 0
  have vals:N row (fun q=>f q.1 q.2):=flags.congr (fun q=>by
    simp only [f,decide_eq_true_eq,Fin.val_inj,Function.comp_apply]
    by_cases h:q.2.val<(i q.1).val <;>simp [h])
  exact (sumFin s _ f (fun x=>(C x).sites) (arg s C raw.first 2) vals).congr (fun x=>congrArg tally ((C x).position_sum _).symm)

theorem owner (k:α→ℕ) (u:(x:α)→Fin (C x).Size) (copy_:N s k) (code_:N s (fun x=>(u x).val)):
    N s (fun x=>(C x).ownerNumber (k x) (u x)):=by
  let row:=fun q:Σx,Fin (C x).I=>pair (s q.1) (tally q.2.val)
  have ctx:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have actual:=ctx.then_ (raw.reindex Sigma.fst)
  have j:N row (fun x=>x.2.val):=(copy row).computes.second
  have id_:=label_id row (C∘Sigma.fst) actual Sigma.snd j
  have rank_:=position_ row (C∘Sigma.fst) actual Sigma.snd j
  have same_:=equals id_ (ctx.then_ (code_.reindex Sigma.fst))
  have pos_:=equals rank_ (ctx.then_ (copy_.reindex Sigma.fst))
  have v:=plus (var_ row (C∘Sigma.fst) actual.first Sigma.snd j) (const row 1)
  have selected:=chooseN pos_ (chooseN same_ v (const row 0)) (const row 0)
  let f:=fun (x:α) (j:Fin (C x).I)=>if (C x).present (k x) (u x) j then ((C x).var j).val+1 else 0
  have vals:N row (fun q=>f q.1 q.2):=selected.congr (fun q=>by
    simp only [f,Source.present,decide_eq_true_eq,Fin.val_inj,Function.comp_apply]
    by_cases h:(C q.1).position q.2=k q.1 <;>simp [h])
  exact sumFin s _ f (fun x=>(C x).sites) (arg s C raw.first 2) vals
end Input
end Paper7.MainUniform.Scope
#print axioms Paper7.MainUniform.Scope.Input.label_id
#print axioms Paper7.MainUniform.Scope.Input.owner
