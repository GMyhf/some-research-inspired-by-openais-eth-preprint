import Paper7.MainUniformGroupTerms

/-! Derive the row inputs for each signed literal and physically emit every
factor, including empty clauses. The source provides only signed incidence
data, marker inputs, correction masks and the ordinary scanner coordinates. -/
noncomputable section
namespace Paper7.MainUniform.GroupTerms.Work
open Postfix JetCompilation JetTerms Scope RowTerm TupleScan ScanLayout
open NativeDfsControl NativeDfsControl.Files Numbers

theorem candidate:Computes file (TupleScan.Candidate.source∘a):=(copy file).computes.first
theorem base_:Computes file (fun p=>p.a.q.p.input):=candidate.first.first.second
theorem raw:Computes file (fun p=>p.c.raw):=base_.first
theorem data_:Computes file (fun p=>p.d.file):=(copy file).computes.second.first
theorem orders:N file (fun p=>p.d.J):=data_.first.first
theorem bits:N file (fun p=>p.d.W):=data_.first.second
theorem prim (j:Fin 7):N file (fun p=>p.c.input.dims j):=Input.arg file (fun p=>p.c.input) raw j
theorem time (j:Fin 3):N file (fun p=>p.a.q.p.dims j):=base_.then_ ((Base.param j).reindex (fun p:Work=>p.a.q.p))
theorem gid:N file (fun p=>p.a.g.val):=candidate.second.first
theorem unit_:Computes file (fun p=>p.unit.file):=JetTerms.one orders bits (fun p=>Nat.zero_lt_two.trans_le p.width)
theorem zero_:Computes file (fun p=>p.zero.file):=JetTerms.blank orders bits (fun p=>Nat.zero_lt_two.trans_le p.width)
theorem global_:Computes file (fun p=>p.a.mask):=candidate.then_ (Candidate.global_file.reindex a)

abbrev OccSlot:=Σp:Work,Fin p.c.I
def occSrc (z:OccSlot):Word:=pair z.1.file (tally z.2.val)
theorem ctx:Computes occSrc (file∘Sigma.fst):=(copy occSrc).computes.first
theorem occIx:N occSrc (fun z=>z.2.val):=(copy occSrc).computes.second
def axis_ (z:OccSlot):Axis:=z.1.axis z.2
theorem ask:Computes occSrc (Axis.file∘axis_):=by
  have field_ (u:Fin 3):N occSrc (fun z=>z.1.a.q.p.dims u):=ctx.then_ ((time u).reindex Sigma.fst)
  have args:= (field_ 0).both ((field_ 1).both ((plus (field_ 2) (const occSrc 1)).both ((const occSrc 0).both (occIx.both (constant occSrc []).computes))))
  have q:= (ctx.then_ (raw.reindex Sigma.fst)).both (args.both ((ctx.then_ (global_.reindex Sigma.fst)).both ctx.second.second))
  have i:=ctx.then_ (orders.reindex Sigma.fst);have w:=ctx.then_ (bits.reindex Sigma.fst)
  exact (i.both (w.both (constant occSrc []).computes)).both q
theorem rowTerm:Computes occSrc (fun z=>(z.1.axis z.2).term_.file):=ask.then_ (Axis.computed.reindex axis_)
theorem sign_:Computes occSrc (fun z=>[z.1.d.sign z.2]):=
  FilterRank.bit_ occSrc (fun z=>z.1.c.I) (fun z=>z.1.d.sign) (fun z=>z.2) ctx.second.first.second.first occIx
theorem rejected_:Computes occSrc (fun z=>(z.1.reject z.2).file):=by
  have comp:=JetTerms.complement_ (fun z:OccSlot=>(z.1.axis z.2).term_) (ctx.then_ (orders.reindex Sigma.fst))
    (ctx.then_ (bits.reindex Sigma.fst)) (fun z=>Nat.zero_lt_two.trans_le z.1.width) rowTerm
  exact JetTerms.choose sign_ comp rowTerm

abbrev FacSlot:=Σp:Work,Fin p.c.F
def facSrc (z:FacSlot):Word:=pair z.1.file (tally z.2.val)
theorem root:Computes facSrc (file∘Sigma.fst):=(copy facSrc).computes.first
theorem facIx:N facSrc (fun z=>z.2.val):=(copy facSrc).computes.second
abbrev PairSlot:=Σz:FacSlot,Fin z.1.c.I
def pairSrc (z:PairSlot):Word:=pair (facSrc z.1) (tally z.2.val)
def slot (z:PairSlot):OccSlot:=⟨z.1.1,z.2⟩
theorem slot_:Computes pairSrc (occSrc∘slot):=(copy pairSrc).computes.first.first.both (copy pairSrc).computes.second
theorem factor_:Computes facSrc (fun z=>(z.1.factor z.2).file):=by
  let either:=fun (z:FacSlot) (i:Fin z.1.c.I)=>if z.1.c.fac i=z.2 then z.1.reject i else z.1.unit
  have old:=slot_.first
  have src:=old.then_ (raw.reindex (fun z:PairSlot=>z.1.1))
  have idx:=Input.fac_ pairSrc (fun z=>z.1.1.c.input) src (fun z=>z.2) (copy pairSrc).computes.second
  have pick:Computes pairSrc (fun z=>[decide (z.1.1.c.fac z.2=z.1.2)]):=
    (equals idx (copy pairSrc).computes.first.second).congr (fun z=>by simp only [Fin.val_inj];rfl)
  have content:Computes pairSrc (fun z=>(either z.1 z.2).file):=by
    apply (JetTerms.choose pick (slot_.then_ (rejected_.reindex slot)) (old.then_ (unit_.reindex (fun z:PairSlot=>z.1.1)))).congr
    intro z;simp only [either,decide_eq_true_eq,slot]
  let n:=fun z:FacSlot=>z.1.d.J
  let s:=fun z:FacSlot=>Term.folded true z.1.unit (List.ofFn (either z))
  have out:Computes facSrc (fun z=>(s z).file):=Postfix.fold_ facSrc n (fun z=>z.1.c.I) (fun _=>true) _ either
    (root.then_ ((prim 2).reindex Sigma.fst)) (constant facSrc [true]).computes (root.then_ (unit_.reindex Sigma.fst)) content
  exact JetTerms.complement_ s (root.then_ (orders.reindex Sigma.fst)) (root.then_ (bits.reindex Sigma.fst)) (fun z=>Nat.zero_lt_two.trans_le z.1.width) out

theorem owned_:Computes facSrc (fun z=>(z.1.owned z.2).file):=by
  let id_:=fun z:FacSlot=>finSumFinEquiv (.inr z.2:Fin z.1.c.V⊕Fin z.1.c.F)
  have id:N facSrc (fun z=>(id_ z).val):=plus (root.then_ ((prim 0).reindex Sigma.fst)) facIx
  have lab:=MeasurementFiles.group_ facSrc (fun z=>z.1.c.input) id_ (fun z=>z.1.a.q.p.t) (root.then_ (raw.reindex Sigma.fst)) id (root.then_ ((time 2).reindex Sigma.fst))
  have g:=root.then_ (gid.reindex Sigma.fst)
  have pick:Computes facSrc (fun z=>[decide (z.1.c.fgroup z.2 z.1.a.q.p.t=z.1.a.g)]):=
    (equals lab g).congr (fun z=>by simp only [Fin.val_inj];rfl)
  apply (JetTerms.choose pick factor_ (root.then_ (unit_.reindex Sigma.fst))).congr
  intro z;simp only [owned,decide_eq_true_eq]
end Paper7.MainUniform.GroupTerms.Work
#print axioms Paper7.MainUniform.GroupTerms.Work.factor_
#print axioms Paper7.MainUniform.GroupTerms.Work.owned_
