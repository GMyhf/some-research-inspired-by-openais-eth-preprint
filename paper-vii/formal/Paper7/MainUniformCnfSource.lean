import Paper7.MainUniformClauseFile

/-! Public ragged CNF records and a single declared mark mask. The two
formal names for a marked variable are consecutive primary wires. -/
noncomputable section
namespace Paper7.MainUniform.CnfSource
open DefinitionalCNF ClausePrefix NativeDfsControl NativeDfsControl.Files Numbers Labels MarkedIncidence SumDispatch
open scoped BigOperators
structure Input where
  n : ℕ
  k : ℕ
  formula : CNF (Fin n)
  marked : Fin n→Bool
  kpos : 0<k
  width : ∀c∈formula,c.length≤k
namespace Input
def c (p:Input):ℕ:=p.formula.length
def wire (p:Input) (v:Fin p.n) (b:Bool):Fin (p.n*2):=finProdFinEquiv (v,finTwoEquiv.symm b)
def pin (p:Input) (v:Fin p.n) (b:Bool):Option (Fin (p.n*2)):=if p.marked v then some (p.wire v b) else none
def raw (p:Input):Raw:=⟨p.n,p.c,p.k,p.n*2,p.kpos,fun f j=>p.formula[f.val][j.val]?,p.pin⟩
def dims (p:Input):Fin 3→ℕ:=![p.n,p.c,p.k]
def clause {v:ℕ} (r:Clause (Fin v)):Word:=pair (tally r.length) (Records.serial (r.map Raw.signed))
def file (p:Input):Word:=pair (tuple p.dims) (pair (Records.serial (p.formula.map clause)) (List.ofFn p.marked))
theorem arg (j:Fin 3):N file (fun p=>p.dims j):=(copy file).computes.first.then_ (tuple_field _ j).computes
theorem positions:N file (fun p=>p.c*p.k):=mul (arg 1) (arg 2)
theorem headers:Computes file (fun p=>tuple p.raw.dims):=
  (arg 0).both ((arg 1).both ((arg 2).both ((mul (arg 0) (const file 2)).both (constant file []).computes)))

abbrev At:=Item (fun p:Input=>p.c*p.k)
def src:=key file (n:=fun p=>p.c*p.k)
def spot (z:At):Fin z.1.c×Fin z.1.k:=finProdFinEquiv.symm z.2
def part (z:At):Clause (Fin z.1.n):=z.1.formula[(spot z).1.val]
theorem old:Computes src (file∘Sigma.fst):=SumDispatch.source file _
theorem num_:N src (fun z=>z.2.val):=ordinal file _
theorem i_:N src (fun z=>(spot z).1.val):=quot num_ (old.then_ ((arg 2).reindex Sigma.fst)) (fun z=>z.1.kpos)
theorem j_:N src (fun z=>(spot z).2.val):=rem_ num_ (old.then_ ((arg 2).reindex Sigma.fst)) (fun z=>z.1.kpos)
theorem readClause:Computes src (fun z=>clause (part z)):=by
  let f:=fun z:At=>z.1.formula.map clause
  let j:=fun z:At=>(⟨(spot z).1.val,by simpa only [f,List.length_map] using (spot z).1.isLt⟩:Fin (f z).length)
  apply (Records.get_ src f j old.second.first i_).congr;intro z;simp only [f,j,List.getElem_map];rfl

theorem present:Computes src (fun z=>Raw.code (z.1.raw.item (z.1.raw.slot.symm z.2))):=by
  let count:=fun z:At=>(part z).length
  have length_:N src count:=readClause.first
  let on_:=fun z:At=>decide ((spot z).2.val<count z)
  apply PermissionBridgeOrdinary.cases_file src _ on_ (lt_ j_ length_)
  · apply (constant _ (Raw.code (none:Option (Fin 0×Bool)))).computes.congr;intro z
    change _=Raw.code ((part z.val)[(spot z.val).2.val]?)
    have h:=of_decide_eq_false z.property;rw [List.getElem?_eq_none (by exact Nat.le_of_not_gt h)];rfl
  · let X:={z:At//on_ z=true};let v:X→At:=Subtype.val
    let f:=fun z:X=>(part z.val).map Raw.signed
    let j:=fun z:X=>(⟨(spot z.val).2.val,by simpa only [f,List.length_map] using of_decide_eq_true z.property⟩:Fin (f z).length)
    have data_:=Records.get_ (src∘v) f j (readClause.second.reindex v) (j_.reindex v)
    apply ((constant (src∘v) [true]).computes.both data_).congr
    intro z;change pair [true] (f z)[(j z).val]=Raw.code ((part z.val)[(spot z.val).2.val]?)
    rw [List.getElem?_eq_getElem (of_decide_eq_true z.property)]
    simp only [f,j,List.getElem_map];rfl

theorem literalRecords:Computes file (fun p=>Records.serial (List.ofFn (fun i:Fin p.raw.A=>Raw.code (p.raw.item (p.raw.slot.symm i))))):=
  Records.table file (fun p=>p.c*p.k) _ positions present
abbrev VQ:=Item Input.n
def vq:=key file (n:=Input.n)
theorem v_:N vq (fun z=>z.2.val):=ordinal file Input.n
theorem flag:Computes vq (fun z=>[z.1.marked z.2]):=
  FilterRank.bit_ vq (fun z=>z.1.n) (fun z=>z.1.marked) Sigma.snd ((SumDispatch.source file Input.n).second.second) v_
theorem name_ (b:Bool):Computes vq (fun z=>entry (z.1.pin z.2 b)):=by
  have address:N vq (fun z=>(z.1.wire z.2 b).val):=plus (const vq (finTwoEquiv.symm b).val) (mul (const vq 2) v_)
  have marked_:= (constant vq [true]).computes.both address
  have neutral:= (constant vq (entry (none:Option (Fin 0)))).computes
  apply (Loops.choose flag marked_ neutral).congr;intro z
  change (if z.1.marked z.2 then _ else _)=_
  by_cases h:z.1.marked z.2=true <;>simp only [h,pin,if_true,Bool.false_eq_true,if_false] <;>rfl

theorem prepared:Computes file (Raw.source∘raw):=
  headers.both (literalRecords.both (Records.table file Input.n (fun p=>p.raw.primaryFile) (arg 0) ((name_ false).both (name_ true))))
end Input
end Paper7.MainUniform.CnfSource
#print axioms Paper7.MainUniform.CnfSource.Input.prepared
