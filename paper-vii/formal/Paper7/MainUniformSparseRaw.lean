import Paper7.MainUniformSparseTraversal
import Paper7.MainUniformSparseTerminal

/-! The original ragged marked input supplies all formula and parameter
bits to disjoint sparsification. Its node allowance is printed by the
physical exponential-tally routine before the queue machine runs. -/
noncomputable section
namespace Paper7.MainUniform.SparseRaw
open MainSparse CnfSource SparseQueue SparseTerminal SparseLogic NativeDfsControl NativeDfsControl.Files Numbers WorkTape
open scoped BigOperators
structure Original (k:ℕ) where
  input : CnfSource.Input
  fixed : input.k=k
  positive : 0 < input.n
  logarithm : 0<Nat.clog 2 input.n
variable {k:ℕ}
namespace Original
def n (p:Original k):ℕ:=p.input.n
def source (p:Original k):Word:=p.input.file
def t (p:Original k):ℕ:=outerParameter k p.n
def problem (p:Original k):Problem k:=
  ⟨p.n,p.t,⟨fromList p.input.formula,fun C h=>(input_width _ _ p.input.width C h).trans_eq p.fixed⟩⟩
def power (p:Original k):ℕ:=2^(p.n/2^p.t)
def outerBill (p:Original k):ℕ:=p.source.length+p.power
theorem sourceFee (p:Original k):p.source.length≤p.outerBill:=Nat.le_add_right ..
theorem nv:N (source (k:=k)) n:=(CnfSource.Input.arg 0).reindex input
theorem exp_:N (source (k:=k)) (fun p=>p.n/2^p.t):=by
  have t_:N source (t (k:=k)):=SparseSchedule.outer k nv (fun p=>p.positive) (fun p=>p.logarithm)
  have two:=TupleWords.Grid.power (source (k:=k)) (fun _=>2) t (fun p=>2*p.n) (fun _=>Nat.zero_lt_two)
    (fun p=>(Nat.pow_le_pow_right Nat.zero_lt_two (Nat.findGreatest_le _)).trans (SparseSchedule.ceiling _ p.positive)) (const source 2) t_ (mul (const source 2) nv)
  exact quot nv two (fun p=>Nat.two_pow_pos _)
theorem prep:Priced (outerBill (k:=k)) source (Problem.input∘problem):=by
  have power_:Priced outerBill (source (k:=k)) (fun p=>tally p.power):=exponential source _ exp_
  have saved:=preserve power_ sourceFee;let ctx:=fun p:Original k=>pair (tally p.power) p.source
  have src:Computes ctx source:=(copy ctx).computes.second
  obtain ⟨m,_,d⟩:=SparseSchedule.parameters k (nv (k:=k)) (fun p=>p.positive) (fun p=>p.logarithm)
  have hd:= (src.then_ nv).both (src.then_ m)
  have depth:=src.then_ d
  have cap:=mul (mul (const ctx 4) (plus depth (const ctx 1))) (copy ctx).computes.first
  have form_:=src.then_ (SparseInput.normalized k (p:=input) (fun p=>p.fixed) (copy source).computes)
  exact read_after saved sourceFee (hd.both (depth.both (form_.both cap)))
def masks (p:Original k):=p.problem.state p.problem.rounds |>.done_
def count (p:Original k):ℕ:=p.masks.length
def table (p:Original k):Word:=p.problem.output
theorem traversal (k2:2≤k):Priced (outerBill (k:=k)) source table:=read_after prep sourceFee ((Problem.computed k2).reindex problem)
theorem count_pos (p:Original k):0<p.count:=by
  have nonempty (T:MainSparse.Tree (Fin p.n)):T.leaves≠[]:=by
    induction T with|leaf F=>simp [MainSparse.Tree.leaves]|branch l r ih _=>simp [MainSparse.Tree.leaves,ih]
  have h:=nonempty (SparseCodes.sparsify p.problem.source.val k p.problem.M)
  rw [←p.problem.finished] at h
  exact List.length_pos_iff.mpr (fun z=>by change p.masks=[] at z;change (p.masks.reverse.map Subtype.val)≠[] at h;simp [z] at h)
def rows (p:Original k):ℕ:=leafOccurrence k p.t*p.n+1
def F (p:Original k) (j:Fin p.count):Bounded p.n k:=p.masks[j.val]
theorem hit (p:Original k) (j:Fin p.count):
    (p.F j).val∈(SparseCodes.sparsify p.problem.source.val k p.problem.M).leaves:=by
  rw [←p.problem.finished];exact List.mem_map.mpr ⟨p.F j,List.mem_reverse.mpr (List.getElem_mem ..),rfl⟩
theorem cap (p:Original k) (kp:0<k) (j:Fin p.count):freq k (p.F j).val≤p.rows:=by
  let G:=(p.F j).val;let B:=leafOccurrence k p.t
  have each (v:Fin p.n):occurrence G (v,false)+occurrence G (v,true)≤B:=
    SparseCodes.sparsify_leaf _ k p.problem.M (parameter_test k p.t).1 kp p.problem.source.property G (p.hit j) v
  have lit:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>each v)
  rw [←literal_sum] at lit;simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at lit
  rw [freq_eq];have h:=clauses_bound G;change G.card≤B*p.n+1;rw [Nat.mul_comm];omega
def leaf (p:Original k) (k2:2≤k) (j:Fin p.count):Leaf k:=
  ⟨p.n,p.positive,k2,p.F j,p.rows,p.cap (Nat.zero_lt_two.trans_le k2) j,p.input.marked⟩
theorem sum {T:Type} [CommSemiring T] (p:Original k) (k2:2≤k) (w:ℕ→T):
    (List.ofFn (fun j=>(p.leaf k2 j).cnf.polynomial w)).sum=p.input.polynomial w:=by
  classical
  let a:=fun x:Fin p.n→Bool=>∏v,if p.input.marked v then w (p.input.wire v (x v)).val else 1
  let f:=fun G:Form (Fin p.n)=>weight G a
  have term (j:Fin p.count):(p.leaf k2 j).cnf.polynomial w=f (p.F j).val:=(p.leaf k2 j).value w
  have seq:List.ofFn (fun j:Fin p.count=>(p.F j).val)=p.masks.map Subtype.val:=by
    apply List.ext_getElem
    · simp [count]
    · intro j _ _;simp only [List.getElem_ofFn,List.getElem_map];rfl
  calc _=((p.masks.map Subtype.val).map f).sum:=by simp_rw [term];rw [←seq,List.map_ofFn];rfl
       _=((SparseCodes.sparsify p.problem.source.val k p.problem.M).leaves.map f).sum:=by rw [←p.problem.finished];simp only [List.map_reverse,List.sum_reverse];rfl
       _=weight (fromList p.input.formula) a:=SparseCodes.sparsify_value _ k p.problem.M a
       _=_:=by
         unfold weight Input.polynomial
         have eq_ (x:Fin p.n→Bool):models (fromList p.input.formula) x↔DefinitionalCNF.Holds p.input.formula x:=
           (normalize_models _ _).symm.trans (model_bridge _ x)
         simp_rw [propext (eq_ _)]
         rw [←Finset.sum_filter,←Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
end Original
end Paper7.MainUniform.SparseRaw
#print axioms Paper7.MainUniform.SparseRaw.Original.traversal
#print axioms Paper7.MainUniform.SparseRaw.Original.sum
