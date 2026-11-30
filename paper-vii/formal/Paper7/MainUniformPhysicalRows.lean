import Paper7.MainUniformTaylorMismatch

/-! Ordinary-file generation of a physical replacement-row numerator
and its nonzero common denominator from the actual bounded incidence
array. The node is one of the original nodes 1,...,Q. -/
noncomputable section
namespace Paper7.MainUniform.Physical
open Scope NativeDfsControl NativeDfsControl.Files Numbers MainLayout PhysicalChart Polynomial
open scoped BigOperators Polynomial

structure Query where
  c : Scope.Bounded
  lo : ℕ
  k : ℕ
  node : Fin c.Q
  j : ℕ
  i : Fin c.I
  v : Fin c.V
  interval : lo+k≤c.Q

namespace Query
def t (p:Query):ℕ:=p.node.val+1
def W (p:Query):ℕ:=Walk.precision p.c.Q
def input (p:Query):Scope.Input:=p.c.input
def params (p:Query):Fin 6→ℕ:=![p.lo,p.k,p.t,p.j,p.i.val,p.v.val]
def file (p:Query):Word:=pair p.c.raw (tuple p.params)
def u (p:Query):Walk.L p.c.toSource:=(p.c.packing.place p.i).2
def denominator (p:Query):ℤ:=(p.k.factorial*p.c.Q.factorial:ℕ)
def numerator (p:Query):ℤ:=(taylor (p.t:ℤ) (intPhysical p.c.packing p.lo p.k p.i p.v)).coeff p.j
def term_ (p:Query) (y:Fin p.c.Size):ℤ:=
  if selected p.c.code p.c.packing p.i p.v y then intMatrix p.lo p.k p.u (p.c.code.symm y)*
    (beta (p.t:ℤ) (mismatch p.u (p.c.code.symm y))).poly.coeff p.j else 0

theorem arg (h:Fin 6):N file (fun p=>p.params h):=(copy file).computes.second.then_ (tuple_field params h).computes
theorem source_:Computes file (fun p=>p.input.file):=(copy file).computes.first
theorem job:Computes file (fun p=>p.input.job):=source_.both (source_.then_ (Input.labels_file.reindex input))
theorem count:N file (fun p=>p.c.Q):=Input.arg file input source_ 3
theorem capacity (p:Query):p.c.Q+1<2^p.W:=Walk.precision_room _
theorem width:N file W:=Walk.precision_ file _ count
theorem numcode:N file (fun p=>(p.c.code p.u).val):=
  (Input.label_id file input job Query.i (arg 4)).congr (fun p=>congrArg (fun z:Fin p.c.Size=>tally z.val) (p.c.code_id p.i).symm)
theorem copy_id:N file (fun p=>p.c.position p.i):=Input.position_ file input job Query.i (arg 4)
theorem den:Words.Out file W denominator:=by
  have small (p:Query):p.k+1<2^p.W:=
    (Nat.succ_le_succ ((Nat.le_add_left _ _).trans p.interval)).trans_lt p.capacity
  have a:=Taylor.factorial file W Query.k (fun p=>Walk.precision_pos p.c.Q) small width (arg 1)
  have b:=Taylor.factorial file W (fun p=>p.c.Q) (fun p=>Walk.precision_pos p.c.Q) capacity width count
  apply (Words.arithmetic file W _ _ .mul a b).congr
  intro p;simp only [Words.operation,denominator,Nat.cast_mul]
theorem diagonal:Words.Out file W (fun p=>if p.v=p.c.var p.i then (common p.k p.c.Q).poly.coeff p.j else 0):=by
  have z:=Taylor.zero_ file W width
  have d:=Taylor.select file W _ _ _ (equals (arg 3) (const file 0)) den z
  have var_:=Input.var_ file input source_ Query.i (arg 4)
  apply (Taylor.select file W _ _ _ (equals (arg 5) var_) d z).congr
  intro p;dsimp only
  change NativeBinary.encode p.W (((if decide (p.v.val=(p.c.var p.i).val) then (if decide (p.j=0) then p.denominator else 0) else 0):ℤ):FinitePrecision.Word p.W)=_
  simp only [decide_eq_true_eq,Fin.val_inj,common_poly,coeff_C,denominator]

abbrev Row:=Σp:Query,Fin p.c.Size
def row (r:Row):Word:=pair r.1.file (tally r.2.val)
def owner (r:Row):ℕ:=r.1.c.ownerNumber (r.1.c.position r.1.i) r.2
def hit (r:Row):Bool:=selected r.1.c.code r.1.c.packing r.1.i r.1.v r.2
def source (r:Row):Scope.Input:=r.1.input
def first (r:Row):Walk.L (source r).toSource:=r.1.u
def last (r:Row):Walk.L (source r).toSource:=r.1.c.code.symm r.2
theorem old:Computes row (file∘Sigma.fst):=(copy row).computes.first
theorem idx:N row (fun r=>r.2.val):=(copy row).computes.second
theorem wrow:N row (W∘Sigma.fst):=old.then_ (width.reindex Sigma.fst)
theorem rawrow:Computes row (fun r=>(source r).file):=old.then_ (source_.reindex Sigma.fst)
theorem lhs:N row (fun r=>((source r).code (first r)).val):=old.then_ (numcode.reindex Sigma.fst)
theorem rhs:N row (fun r=>((source r).code (last r)).val):=idx.congr (fun r=>by simp only [last,source,input,Bounded.input,Equiv.apply_symm_apply])
theorem value_owner:N row owner:=Input.owner row source (old.then_ (job.reindex Sigma.fst)) _ Sigma.snd (old.then_ (copy_id.reindex Sigma.fst)) idx

theorem selected_ (r:Row):decide (owner r=r.1.v.val+1)=hit r:=by
  let p:=r.1
  change decide (p.c.ownerNumber (p.c.position p.i) r.2=p.v.val+1)=decide (p.c.cell (p.c.position p.i) (p.c.code (p.c.code.symm r.2))=some p.v)
  rw [p.c.number,Equiv.apply_symm_apply]
  cases p.c.cell (p.c.position p.i) r.2 with
  | none=>simp [Labels.Table.optionCode]
  | some a=>simp [Labels.Table.optionCode,Fin.val_inj]

theorem flag:Computes row (fun r=>[hit r]):=by
  have v:N row (fun r=>r.1.v.val):=old.then_ ((arg 5).reindex Sigma.fst)
  exact (equals value_owner (plus v (const row 1))).congr (fun r=>congrArg (fun b=>[b]) (selected_ r))

theorem item:Words.Out row (W∘Sigma.fst) (fun r=>r.1.term_ r.2):=by
  have matrix:=Walk.original row source (Query.lo∘Sigma.fst) (Query.k∘Sigma.fst) first last rawrow
    (old.then_ ((arg 0).reindex Sigma.fst)) (old.then_ ((arg 1).reindex Sigma.fst)) lhs rhs (fun r=>r.1.interval)
  have poly:=Taylor.beta_ row source first last (W∘Sigma.fst) (Query.t∘Sigma.fst) (Query.j∘Sigma.fst)
    rawrow wrow (old.then_ ((arg 2).reindex Sigma.fst)) (old.then_ ((arg 3).reindex Sigma.fst)) lhs rhs
    (fun r=>r.1.capacity) (fun r=>Walk.precision_pos r.1.c.Q) (fun r=>r.1.node.isLt)
  exact Taylor.select row (W∘Sigma.fst) hit _ _ flag (Words.arithmetic row (W∘Sigma.fst) _ _ .mul matrix poly)
    (Taylor.zero_ row (W∘Sigma.fst) wrow)

theorem num:Words.Out file W numerator:=by
  have sum:=Words.Fold.apply_ file W (fun p=>p.c.Size) term_ false (fun p=>Walk.precision_pos p.c.Q)
    (fun p=>p.c.size_pos) width (Walk.size_ file input source_) item
  apply (Words.arithmetic file W _ _ .add diagonal sum).congr;intro p
  dsimp only [Words.operation,if_false,Bool.false_eq_true,numerator]
  rw [physical p.c.code p.c.packing]
  simp only [Bool.false_eq_true,if_false,term_,u]

end Query
end Paper7.MainUniform.Physical
#print axioms Paper7.MainUniform.Physical.Query.den
#print axioms Paper7.MainUniform.Physical.Query.num
