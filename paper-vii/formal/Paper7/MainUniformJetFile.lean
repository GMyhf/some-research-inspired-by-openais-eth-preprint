import Paper7.MainUniformJetColumnMachine
import Paper7.MainUniformJetPositions

/-! A single ordinary decider turns a framed polynomial term into its whole
binary-addressed scalar DAG. Arbitrary offsets support appending multiple
programs. The bounds include printing every coefficient and predecessor. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation.Writer
open Postfix Dag NativeDfsControl NativeDfsControl.Files Numbers
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Polynomial

structure Job where
  J : ℕ
  W : ℕ
  B : ℕ
  m : ℕ
  start : ℕ
  a : Term J
  width : 2≤W
  end_ : base J (start+a.count)≤2^B
  legal : valid B W m a
namespace Job
def dims (p:Job):Fin 5→ℕ:=![p.J,p.W,p.B,p.m,p.start]
def file (p:Job):Word:=pair (tuple p.dims) p.a.file
def headers (p:Job):Fin 4→ℕ:=![p.m,p.a.count*stride p.J,p.B,p.W]
def body (p:Job):Word:=(program p.W p.start p.a).flatMap (Row.bytes p.B)
def output (p:Job):Word:=pair (tuple p.headers) p.body
theorem param (j:Fin 5):N file (fun p=>p.dims j):=(copy file).computes.first.then_ (tuple_field dims j).computes
theorem count:N file (fun p=>p.a.count):=(copy file).computes.second.first
abbrev Item:=Σp:Job,Fin p.a.count
def src (x:Item):Word:=pair x.1.file (tally x.2.val)
def token (x:Item):Token x.1.J:=x.1.a.tokens[x.2.val]
def order (x:Item):ℕ:=x.1.start+x.2.val
theorem old:Computes src (file∘Sigma.fst):=(copy src).computes.first
theorem number:N src (fun x=>x.2.val):=(copy src).computes.second
theorem get (j:Fin 5):N src (fun x=>x.1.dims j):=old.then_ ((param j).reindex Sigma.fst)
theorem order_:N src order:=plus (get 4) number
theorem token_:Computes src (fun x=>(token x).file):=by
  let f:=fun x:Item=>x.1.a.tokens.map Token.file
  let j:=fun x:Item=>(⟨x.2.val,by simpa only [f,List.length_map] using x.2.isLt⟩:Fin (f x).length)
  apply (Records.get_ src f j old.second.second number).congr
  intro x;simp only [f,j,token,List.getElem_map]
abbrev Slot:=Σx:Item,Fin x.1.J
def slot (z:Slot):Cell where
  J:=z.1.1.J
  W:=z.1.1.W
  B:=z.1.1.B
  m:=z.1.1.m
  i:=order z.1
  k:=z.2
  t:=token z.1
  width:=z.1.1.width
  room:=by
    have v:z.1.2.val < z.1.1.a.count:=z.1.2.isLt
    exact (Nat.mul_le_mul_right (stride z.1.1.J) (show order z.1+1≤z.1.1.start+z.1.1.a.count by unfold order;omega)).trans z.1.1.end_
  good:=positions _ _ _ _ z.1.1.a z.1.1.legal z.1.2
def source (z:Slot):Word:=pair (src z.1) (tally z.2.val)
theorem slot_file:Computes source (Cell.file∘slot):=by
  have top:Computes source (src∘Sigma.fst):=(copy source).computes.first
  have field_ (j:Fin 5):N source (fun z=>z.1.1.dims j):=top.then_ ((get j).reindex Sigma.fst)
  exact ((field_ 0).both ((field_ 1).both ((field_ 2).both ((top.then_ (order_.reindex Sigma.fst)).both
    ((copy source).computes.second.both (constant source []).computes))))).both (top.then_ (token_.reindex Sigma.fst))
theorem token_body:Computes src (fun x=>(rows x.1.W (order x) (token x)).flatMap (Row.bytes x.1.B)):=by
  have cols:=slot_file.then_ (Cell.column_.reindex slot)
  apply (Records.joined_ src (fun x=>x.1.J) (fun x j=>(col x.1.W (order x) (token x) j).flatMap (Row.bytes x.1.B)) (get 0) cols).congr
  intro x;exact (token_table ..).symm
theorem body_:Computes file body:=by
  have tapes:=Records.joined_ file (fun p=>p.a.count) (fun p j=>(rows p.W (p.start+j.val) p.a.tokens[j.val]).flatMap (Row.bytes p.B)) count token_body
  apply tapes.congr;intro p;exact (body_table ..).symm
theorem computed:Computes file output:=by
  have size:=Numbers.mul count (stride_ (param 0))
  exact ((param 3).both (size.both ((param 2).both ((param 1).both (constant file []).computes)))).both body_
theorem original:∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀p:Job,
    let P:=A*(p.file.length+1)^e
    let rs:=program p.W p.start p.a
    ∃t≤P,FileCall.Returns D o (Fields.word p.file) (Fields.word p.output) t P ∧
      rs.length=p.a.count*stride p.J ∧ readRows p.B p.W rs.length p.body=some (rs,[]) ∧ Checked p.B p.W p.m (base p.J p.start) rs ∧
      ∀(S:Type) [CommRing S] [Algebra ℚ S] (x bank:ℕ→S) (k:Fin p.J),
        run p.W x (base p.J p.start) rs bank (reg p.J (p.start+p.a.count-1) k.val)=(meaning p.W x p.a).coeff k.val:=by
  obtain ⟨D,o,A,e,go⟩:=computed
  refine ⟨D,o,A,e,?_⟩;intro p;obtain ⟨t,ht,h⟩:=go p
  have top:=topology p.B p.W p.m p.start p.a p.legal p.width p.end_
  refine ⟨t,ht,h,program_length ..,?_,top,?_⟩
  · simpa only [body,List.append_nil] using parsed _ p.B p.W [] top.fits
  · intro S _ _ x bank k;exact execute .. 
end Job
end Paper7.MainUniform.JetCompilation.Writer
#print axioms Paper7.MainUniform.JetCompilation.Writer.Job.computed
#print axioms Paper7.MainUniform.JetCompilation.Writer.Job.original
