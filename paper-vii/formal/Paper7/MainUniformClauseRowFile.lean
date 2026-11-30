import Paper7.MainUniformClauseRawFile

/-! Complete truth-table clauses, public output requirements and the
fixed false constraint are emitted at their true indices. -/
noncomputable section
namespace Paper7.MainUniform.ClausePrefix.Raw
open CloneIncidence MarkedIncidence NativeDfsControl NativeDfsControl.Files Numbers Labels SumDispatch
theorem invert {α:Type} {t:α→Word} {b:α→Bool} (h:Computes t (fun x=>[b x])):Computes t (fun x=>[!b x]):=by
  apply (Loops.choose h (constant t [false]).computes (constant t [true]).computes).congr;intro x;cases b x <;>rfl
theorem gate_rows:Computes gateFile (fun z=>z.1.triplet (op z)):=by
  have a:=bitFiles.1;have b:=bitFiles.2
  have middle:Computes gateFile (fun z=>[if (z.1.atom (s z)).2 then !(bits z).2 else (bits z).2]):=by
    apply (Loops.choose signBit (invert b) b).congr;intro z;split_ifs <;>rfl
  have out:Computes gateFile (fun z=>[(bits z).1||(bits z).2]):=by
    apply (Loops.choose a (constant gateFile [true]).computes b).congr;intro z;cases (bits z).1 <;>rfl
  apply triple_ (fun z:G=>fun j:Fin 3=>signed (z.1.literals (op z) j)) (prior.both (invert a)) _ (outputId.both out)
  apply (atomId.both middle).congr;intro z;change pair _ [if (z.1.atom (s z)).2 then !(bits z).2 else (bits z).2]=_
  unfold signed;change _=pair _ [if (z.1.atom (s z)).2 then !(bits z).2 else !!(bits z).2]
  rw [Bool.not_not];rfl

abbrev FQ:=Item Raw.c
def fq:=key source (n:=Raw.c)
theorem end_rows:Computes fq (fun z=>z.1.triplet (.inr (.inl z.2))):=by
  have root:=SumDispatch.source source Raw.c
  have k:=root.then_ ((arg 2).reindex Sigma.fst)
  have num:N fq (fun z=>(z.1.gate (z.1.last z.2)).val):=plus (root.then_ ((arg 0).reindex Sigma.fst))
    (plus (const fq 1) (plus (minus k (const fq 1)) (mul k (ordinal source Raw.c))))
  have a:=num.both (constant fq [true]).computes
  exact triple_ (fun z:FQ=>fun j=>signed (z.1.literals (.inr (.inl z.2)) j)) a a a
def zq:=key source (n:=fun _=>1)
theorem zero_row:Computes zq (fun z=>z.1.triplet (.inr (.inr z.2))):=by
  have num:Numbers.N zq (fun z=>(z.1.zero).val):= (SumDispatch.source source (fun _=>1)).then_ ((arg 0).reindex Sigma.fst)
  have a:=num.both (constant zq [false]).computes
  exact triple_ (fun z:Item (fun _:Raw=>1)=>fun j=>signed (z.1.literals (.inr (.inr z.2)) j)) a a a
def rightKey:=key source (n:=fun p=>p.c+1)
theorem special:Computes rightKey (fun z=>z.1.triplet (.inr (finSumFinEquiv.symm z.2))):=
  SumDispatch.apply_ source Raw.c (fun _=>1) (fun p a=>p.triplet (.inr a)) (arg 1) end_rows zero_row
def rowKey:=key source (n:=S)
theorem rowFile:Computes rowKey (fun z=>z.1.triplet (z.1.row.symm z.2)):=by
  let f:=fun (p:Raw) (a:Fin (p.A*4)⊕Fin (p.c+1))=>a.elim (fun i=>p.triplet (op ⟨p,i⟩)) (fun j=>p.triplet (.inr (finSumFinEquiv.symm j)))
  apply (SumDispatch.apply_ source (fun p=>p.A*4) (fun p=>p.c+1) f (mul a_ (const source 4)) gate_rows special).congr
  intro z;change f z.1 (finSumFinEquiv.symm z.2)=z.1.triplet (z.1.row.symm z.2)
  unfold row;rw [Equiv.symm_trans_apply];cases finSumFinEquiv.symm z.2 <;>rfl

abbrev At:=Item Raw.P
def atKey:=key source (n:=P)
theorem old:Computes atKey (source∘Sigma.fst):=SumDispatch.source source _
theorem i_:N atKey (fun z=>z.2.val):=ordinal source _
theorem r_:N atKey (fun z=>(z.1.address z.2).1.val):=quot i_ (const atKey 3) (fun _=>by decide)
theorem j_:N atKey (fun z=>(z.1.address z.2).2.val):=rem_ i_ (const atKey 3) (fun _=>by decide)
theorem literalFile:Computes atKey (fun z=>signed (z.1.field_ z.2)):=by
  let job:=fun z:At=>(⟨z.1,(z.1.address z.2).1⟩:Item Raw.S)
  have req:Computes atKey (rowKey∘job):=old.both r_
  have row:=req.then_ (rowFile.reindex job)
  exact getFin (fun z:At=>fun j:Fin 3=>signed (z.1.literals (z.1.row.symm (z.1.address z.2).1) j)) (fun z=>(z.1.address z.2).2) row j_
end Paper7.MainUniform.ClausePrefix.Raw
#print axioms Paper7.MainUniform.ClausePrefix.Raw.rowFile
#print axioms Paper7.MainUniform.ClausePrefix.Raw.literalFile
