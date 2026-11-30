import Paper7.MainUniformScopeCellReader

/-! Serialize all copy cells and all actual occurrence positions on
one ordinary machine. Both tables use the same natural occurrence
order and the same pair-of-word code. -/
noncomputable section
namespace Paper7.MainUniform.Scope.Bounded
open NativeDfsControl NativeDfsControl.Files Numbers Labels
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def owners (c:Bounded):Word:=bank c.V (c.copies*c.Size) (expand (fun i:Fin (c.copies*c.Size)=>
  let p:=finProdFinEquiv.symm i
  c.ownerNumber p.1.val p.2))
def ranks (c:Bounded):Word:=bank c.copies c.I (expand c.position)
def identifiers (c:Bounded):Word:=bank c.Size c.I (expand (fun i=>(c.labelID i).val))
def tables (c:Bounded):Word:=pair (tally c.copies) (pair c.identifiers (pair c.ranks c.owners))
def context_ (c:Bounded):Word:=c.input.job

theorem width_:N context_ (fun c=>c.Size):=by
  have src:Computes context_ (fun c=>c.input.file):=(copy context_).computes.first
  let w:=Input.words_ context_ input src
  exact mul w w

theorem height_:N context_ (fun c=>c.copies):=by
  have src:Computes context_ (fun c=>c.input.file):=(copy context_).computes.first
  exact quot (mul (const context_ 2) (Input.arg _ input src 2)) width_ size_pos

abbrev Cell:=Σc:Bounded,Fin (c.copies*c.Size)
def request (p:Cell):Word:=pair (context_ p.1) (tally p.2.val)
theorem read_cell:N request (fun p=>p.1.ownerNumber (finProdFinEquiv.symm p.2).1.val (finProdFinEquiv.symm p.2).2):=by
  let a:=fun p:Cell=>finProdFinEquiv.symm p.2
  have data_:Computes request (context_∘Sigma.fst):=(copy request).computes.first
  have x:=data_.then_ (height_.reindex Sigma.fst)
  have y:=data_.then_ (width_.reindex Sigma.fst)
  have both:=split_file request _ _ _ (fun p:Cell=>p.1.copies_pos) (fun p:Cell=>p.1.size_pos)
    x y (copy request).computes.second
  have dup (p:Cell):split p.1.copies p.1.Size p.1.copies_pos p.1.size_pos p.2.val=a p:=split_fin p.2 _ _
  have left:N request (fun p=>(a p).1.val):=both.1.congr (fun p=>congrArg (fun z=>tally z.1.val) (dup p))
  have right:N request (fun p=>(a p).2.val):=both.2.congr (fun p=>congrArg (fun z=>tally z.2.val) (dup p))
  exact Input.owner request (fun p=>p.1.input) data_ _ _ left right

theorem compiled:Computes (fun c:Bounded=>c.raw) tables:=by
  have pre:Computes (fun c:Bounded=>c.raw) context_:=(copy (fun c:Bounded=>c.raw)).computes.both (Input.labels_file.reindex input)
  have inner:Computes context_ (fun c=>c.input.job):=(copy context_).computes
  have sites:N context_ (fun c=>c.I):=Input.arg _ input inner.first 2
  have vars_:N context_ (fun c=>c.V):=Input.arg _ input inner.first 0
  let ask:=fun z:Σc:Bounded,Fin c.I=>pair (context_ z.1) (tally z.2.val)
  have old:Computes ask (fun z=>z.1.input.job):=(copy ask).computes.first
  have which:N ask (fun z=>z.2.val):=(copy ask).computes.second
  have rank_:=Input.position_ ask (fun z=>z.1.input) old Sigma.snd which
  have id_:=Input.label_id ask (fun z=>z.1.input) old Sigma.snd which
  have rs:Computes context_ ranks:=tabulate context_ (fun c=>c.copies) (fun c=>c.I) (fun c=>c.position)
    (fun c=>c.sites) (fun c i=>(c.fits i).le) height_ sites rank_
  have is_:Computes context_ identifiers:=tabulate context_ (fun c=>c.Size) (fun c=>c.I) (fun c i=>(c.labelID i).val)
    (fun c=>c.sites) (fun c i=>(c.labelID i).isLt.le) width_ sites id_
  let data:=fun (c:Bounded) (p:Fin (c.copies*c.Size))=>c.ownerNumber (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2
  have fit (c:Bounded) (p:Fin (c.copies*c.Size)):data c p≤c.V:=by
    dsimp only [data];rw [Source.number]
    cases c.cell (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2 with
    | none=>exact Nat.zero_le _
    | some v=>exact v.isLt
  have cells:Computes context_ owners:=tabulate context_ (fun c=>c.V) (fun c=>c.copies*c.Size) data
    (fun c=>Nat.mul_pos c.copies_pos c.size_pos) fit vars_ (mul height_ width_) read_cell
  exact pre.then_ (height_.both (is_.both (rs.both cells)))

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀c:Bounded,
    let P:=A*(c.raw.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word c.raw) (Fields.word c.tables) t P ∧
      (∀i,c.packing.cells (c.packing.place i).1 (c.packing.place i).2=some (c.var i)) ∧
      (∀k:Fin c.copies,∀u,c.ownerNumber k.val (c.code u)=Table.optionCode (c.packing.cells k u)) ∧
      (∀i j,c.position i=c.position j→c.labelID i=c.labelID j→i=j):=by
  obtain ⟨D,o,A,e,go⟩:=compiled;refine ⟨D,o,A,e,?_⟩;intro c
  obtain ⟨t,ht,ok⟩:=go c
  exact ⟨t,ht,ok,c.packing.source,fun k u=>c.number k.val (c.code u),fun i j a b=>c.unique i j b a⟩

end Paper7.MainUniform.Scope.Bounded
#print axioms Paper7.MainUniform.Scope.Bounded.compiled
#print axioms Paper7.MainUniform.Scope.Bounded.original
