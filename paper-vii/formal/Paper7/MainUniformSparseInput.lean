import Paper7.MainUniformSparseSetFile

/-! Read the original ragged marked CNF into its normalized live-clause
table. Width-k digit codes are compared to the actual signed records;
repeated literals, repeated clauses, missing slots and zero rows are covered. -/
noncomputable section
namespace Paper7.MainUniform.SparseInput
open MainSparse CnfSource CnfSource.Input SparseCodes SparseLogic SparseBits
open NativeDfsControl NativeDfsControl.Files Numbers SumDispatch
variable {α:Type} {s:α→Word}
def number {n:ℕ} (o:Option (Lit (Fin n))):ℕ:=o.elim (n*2) (fun l=>(names n l).val)
theorem optional {n:α→ℕ} (o:(x:α)→Option (Lit (Fin (n x)))) (nv:N s n) (raw:Computes s (fun x=>ClausePrefix.Raw.code (o x))):
    N s (fun x=>number (o x)):=by
  have val:=plus (chooseN raw.second.second (const s 1) (const s 0)) (mul (const s 2) raw.second.first)
  apply (chooseN raw.first val (mul nv (const s 2))).congr;intro x
  change tally (if (o x).isSome then (if ClausePrefix.Raw.rawSign _ then 1 else 0)+2*ClausePrefix.Raw.rawVar _ else n x*2)=_
  cases h:o x with
  | none=>simp only [h];rfl
  | some l=>rcases l with ⟨v,b⟩;cases b <;>simp only [h] <;>rfl
theorem number_eq {n:ℕ} (v:Fin (n*2)) (o:Option (Lit (Fin n))):number o=v.val↔o=some ((names n).symm v):=by
  cases o with
  | none=>exact ⟨fun eq_=>False.elim (v.isLt.ne' eq_),nofun⟩
  | some l=>change (names n l).val=v.val↔some l=some _
            rw [←Fin.ext_iff,Equiv.apply_eq_iff_eq_symm_apply,Option.some.injEq]
theorem literal {p:α→Input} (origin:Computes s (Input.file∘p)) (f:(x:α)→Fin (p x).c) (fx:N s (fun x=>(f x).val)):
    Reader s (fun x=>(p x).n) (fun x=>(p x).formula[(f x).val].toFinset):=by
  let L:=fun x=>(p x).n*2;let row:=key s (n:=L);let T:=fun a:Item L=>(p a.1).k
  let a:=fun z:Item T=>p z.1.1
  let index:=fun z:Item T=>finProdFinEquiv (f z.1.1,z.2)
  let data:=fun z:Item T=>(⟨a z,index z⟩:Input.At)
  let tape:=key row (n:=T)
  have old:= (source row T).then_ ((source s L).reindex Sigma.fst)
  have org:Computes tape (Input.file∘a):=old.then_ (origin.reindex (Sigma.fst∘Sigma.fst))
  have k_:N row T:=(source s L).then_ ((origin.then_ ((Input.arg 2).reindex p)).reindex Sigma.fst)
  have idx:N tape (fun z=>(index z).val):=plus (ordinal row T) (mul (earlierN k_) (earlierN (earlierN fx)))
  have input_:Computes tape (Input.src∘data):=org.both idx
  let o:=fun z:Item T=>(a z).formula[(f z.1.1).val][z.2.val]?
  have actual:Computes tape (fun z=>ClausePrefix.Raw.code (o z)):=by
    apply (input_.then_ (Input.present.reindex data)).congr;intro z
    change ClausePrefix.Raw.code ((a z).raw.item ((a z).raw.slot.symm (index z)))=_
    change ClausePrefix.Raw.code ((a z).raw.item (finProdFinEquiv.symm (finProdFinEquiv (f z.1.1,z.2))))=_
    rw [Equiv.symm_apply_apply];rfl
  have val:=optional o (org.then_ ((Input.arg 0).reindex a)) actual
  have hit:=someRow k_ (natural val (earlierN (ordinal s L)))
  apply replace hit;intro u;simp only [number_eq,List.mem_toFinset]
  constructor
  · rintro ⟨j,e⟩;exact List.mem_of_getElem? e
  · intro h;obtain ⟨j,hj,eq_⟩:=List.mem_iff_getElem.mp h
    let i:Fin (p u.1).k:=⟨j,hj.trans_le ((p u.1).width _ (List.getElem_mem ..))⟩
    exact ⟨i,(List.getElem?_eq_getElem hj).trans (congrArg some eq_)⟩
set_option maxHeartbeats 900000 in
theorem initial (k:ℕ) {p:α→Input} (origin:Computes s (Input.file∘p)):
    Matrix s (fun x=>(p x).n) k (fun x=>fromList (p x).formula):=by
  let n:=fun x=>(p x).n;let Q:=fun x=>capacity (n x) k
  let row:=key s (n:=Q);let S:=fun z:Item Q=>(p z.1).c
  have raw:Computes row (Input.file∘p∘Sigma.fst):=(source s Q).then_ (origin.reindex Sigma.fst)
  have nv:N s n:=origin.then_ ((Input.arg 0).reindex p)
  have rows:Computes (key row (n:=S)) (fun z:Item S=>(p z.1.1).file):=(source row S).then_ (raw.reindex Sigma.fst)
  have form_:=literal (s:=key row (n:=S)) (p:=fun z:Item S=>p z.1.1) rows (fun z:Item S=>z.2) (ordinal row S)
  have other:=lift (column k nv) Sigma.fst (source row S)
  have num:N row S:=raw.then_ ((Input.arg 1).reindex (p∘Sigma.fst))
  have sizes:N (key row (n:=S)) (fun z=>n z.1.1):=earlierN (n:=S) (earlierN (n:=Q) nv)
  have hit:=someRow num (equal_ sizes form_ other)
  apply replace hit;intro v;simp only [fromList,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨f,e⟩;exact ⟨_,List.getElem_mem ..,e⟩
  · rintro ⟨C,h,e⟩;obtain ⟨j,lt_,rfl⟩:=List.mem_iff_getElem.mp h;exact ⟨⟨j,lt_⟩,e⟩
theorem normalized (k:ℕ) {p:α→Input} (limit:∀x,(p x).k=k) (origin:Computes s (Input.file∘p)):
    Computes s (fun x=>form k (normalize (fromList (p x).formula))):=by
  have nv:=origin.then_ ((Input.arg 0).reindex p)
  apply toTape nv (minimal_ nv (kept nv (initial k origin)) _)
  intro x C h;rw [←limit x];exact input_width _ _ (p x).width C (Finset.mem_filter.mp h).1
end Paper7.MainUniform.SparseInput
#print axioms Paper7.MainUniform.SparseInput.normalized
