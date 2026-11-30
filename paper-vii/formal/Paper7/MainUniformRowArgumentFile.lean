import Paper7.MainUniformRowArgument

/-! The raw incidence table, ordinary argument masks and public indices
determine every gate byte. Empty masks and vanishing coefficients are
legal rational zeroes and use the same Query.file interface. -/
noncomputable section
namespace Paper7.MainUniform.RowArgument.Query
open Scope NativeDfsControl NativeDfsControl.Files NativeBinary Numbers MainLayout PhysicalChart Polynomial
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped BigOperators Polynomial

theorem arg (i:Fin 5):N Query.file (fun p=>p.dims i):=(copy Query.file).computes.second.first.then_ (tuple_field dims i).computes
theorem source:Computes Query.file (fun p=>p.c.input.file):=(copy Query.file).computes.first
theorem vars_:N Query.file (fun p=>p.c.V):=Input.arg Query.file (fun p=>p.c.input) source 0
theorem width:N Query.file W:=Walk.precision_ Query.file _ (Input.arg Query.file (fun p=>p.c.input) source 3)
theorem pointer:N Query.file B:=by
  let n:=fun p:Query=>p.c.V+2
  let s:=fun p=>tally (n p)
  exact (plus vars_ (const Query.file 2)).then_ (NativePublicNumbers.logarithm_from s n (fun _=>Nat.succ_pos _) (copy s)).computes
theorem zero_pair:Computes Query.file (fun p=>encode p.W 0++encode p.W 1):=by
  apply ((Taylor.zero_ Query.file W width).append (Taylor.one_ Query.file W (fun p=>Walk.precision_pos p.c.Q) width)).congr
  intro p;simp only [Int.cast_zero,Int.cast_one]

abbrev Item:=Σp:Query,Fin p.c.V
def src (z:Item):Word:=pair z.1.file (tally z.2.val)
theorem old:Computes src (Query.file∘Sigma.fst):=(copy src).computes.first
theorem ix:N src (fun z=>z.2.val):=(copy src).computes.second
theorem entry_file:Computes src (fun z=>(z.1.entry z.2).file):=by
  have field_ (i:Fin 5):N src (fun z=>z.1.dims i):=old.then_ ((arg i).reindex Sigma.fst)
  exact old.first.both ((field_ 0).both ((field_ 1).both ((field_ 2).both ((field_ 3).both
    ((field_ 4).both (ix.both (constant src []).computes))))))

theorem reads (f:(p:Query)→Finset (Fin p.c.V)) (data_:Prints src (fun i=>mask (f i.1))):
    Computes src (fun z=>[decide (z.2∈f z.1)]):=by
  have inside (i:Item):i.2.val<(mask (f i.1)).length:=by simpa only [mask,List.length_ofFn] using i.2.isLt
  apply (UniformStream.Raster.read_bit src (fun i=>i.2.val) (fun i=>mask (f i.1)) (copy src).second data_ inside).computes.congr
  intro z;dsimp only
  rw [List.getElem?_eq_getElem (inside z)];simp only [Option.getD_some,mask,List.getElem_ofFn]

theorem flag:Computes src (fun z=>[z.1.enabled z.2]):=by
  have a:=reads U (copy src).first.second.second.first
  have b:=reads T (copy src).first.second.second.second
  have j:N src (fun z=>z.1.j):=old.then_ ((arg 3).reindex Sigma.fst)
  apply (Loops.choose (equals j (const src 0)) a b).congr;intro z
  dsimp only;simp only [decide_eq_true_eq,enabled];split_ifs <;>rfl

theorem field_bits {α:Type} (s:α→Word) (w i:α→ℕ) (bound:∀x,i x<2^w x) (width_:N s w) (address:N s i):
    Computes s (fun x=>CircuitEncoding.Code.field (w x) (i x)):=by
  let ctx:=fun x=>pair (tally (w x)) (tally (i x))
  exact (width_.both address).then_ (NativePublicNumbers.binary_from ctx w i bound (copy ctx).first (copy ctx).second).computes

theorem ptr:Computes src (fun z=>CircuitEncoding.Code.field z.1.B z.2.val):=
  field_bits src (B∘Sigma.fst) (fun z=>z.2.val) (fun z=>z.2.isLt.trans_le ((Nat.le_add_right _ _).trans
    (Nat.le_pow_clog (by decide:1<2) (z.1.c.V+2)))) (old.then_ (pointer.reindex Sigma.fst)) ix

theorem emitted:Computes src (fun z=>(z.1.add z.2.val).bytes z.1.B):=by
  have signed:=entry_file.then_ (Physical.Query.computed.reindex (fun z:Item=>z.1.entry z.2))
  have zero_:=old.then_ (zero_pair.reindex Sigma.fst)
  have value:=Loops.choose flag signed zero_
  apply (((constant src [false,false,true]).computes.append ptr).append ((constant _ [true]).computes.append value)).congr
  intro z
  have key:z.1.id_ z.2.val=z.2:=Fin.ext (Nat.mod_eq_of_lt z.2.isLt)
  simp only [add,Dag.Row.bytes,Dag.Atom.bytes,scalar,key,Function.comp_apply,List.cons_append,List.nil_append]
  by_cases h:z.1.enabled z.2 <;>simp [h,coeff_,zero,Physical.Query.answer,Physical.Query.W,W,entry]

theorem schema:Computes Query.file header:=(const Query.file 0).both ((plus vars_ (const Query.file 1)).both (pointer.both (width.both (constant Query.file []).computes)))
theorem computed:Computes Query.file output:=by
  let record:=fun (p:Query) (i:ℕ)=>(p.add i).bytes p.B
  have entries:=((copy Query.file).computes.both vars_).then_ (Computes.batch Query.file (fun p=>p.c.V) record (fun p=>p.c.variable_pos) emitted)
  have start:Computes Query.file (fun p=>p.seed.bytes p.B):=by
    apply ((((constant Query.file [false,true]).computes.append zero_pair).append (constant Query.file [true]).computes).append zero_pair).congr
    intro p;simp only [seed,zero,Dag.Row.bytes,Dag.Atom.bytes,List.cons_append,List.nil_append,List.append_assoc]
  have body:Computes Query.file payload:=by
    apply (start.append entries).congr;intro p
    simp only [payload,rows,List.flatMap_cons,List.flatMap_map,NativeDfsBatch.collected,record]
  exact schema.both body

theorem target_expr (p:Query) (env:Unit→ℚ[X]):(MainScalar.rowArg (I:=Unit) (fun v=>(p.entry v).rowPolynomial)
    ((p.node.val+1:ℕ):ℚ) p.U p.T).evalMap (RingHom.id ℚ[X]) env=p.target:=by
  simp only [MainScalar.rowArg,TreeDescent.Expr.evalMap,TreeDescent.Op.eval,MainScalar.finiteSum_map,
    TreeDescent.Wire.evalMap,Sum.elim_inr,RingHom.id_apply,target]
  rw [Finset.sum_coe_sort p.U (fun v=>C ((p.entry v).rowPolynomial.eval ((p.node.val+1:ℕ):ℚ))),
    Finset.sum_coe_sort p.T (fun v=>(taylor ((p.node.val+1:ℕ):ℚ) (p.entry v).rowPolynomial).divX*X)]

theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:Query,
    let P:=A*(p.file.length+1)^e
    ∃t≤P,FileCall.Returns D o (Fields.word p.file) (Fields.word p.output) t P ∧
    Dag.readRows p.B p.W (p.c.V+1) p.payload=some (p.rows p.c.V,[]) ∧ Dag.Checked p.B p.W 0 0 (p.rows p.c.V) ∧
    ∀(S:Type) [CommRing S] [Algebra ℚ S] (x m:ℕ→S),Dag.run p.W x 0 (p.rows p.c.V) m p.c.V=algebraMap ℚ S (p.target.coeff p.j):=by
  obtain ⟨D,o,A,e,go⟩:=computed;refine ⟨D,o,A,e,?_⟩;intro p
  obtain ⟨t,ht,ok⟩:=go p;refine ⟨t,ht,ok,p.parsed,p.checked _ le_rfl,?_⟩
  intro S _ _ x m;rw [executed,←Fin.sum_univ_eq_sum_range,←p.matches_arg]
  congr 1;apply Finset.sum_congr rfl;intro v _
  rw [show p.id_ v.val=v from Fin.ext (Nat.mod_eq_of_lt v.isLt)]

end Paper7.MainUniform.RowArgument.Query
#print axioms Paper7.MainUniform.RowArgument.Query.target_expr
#print axioms Paper7.MainUniform.RowArgument.Query.original
