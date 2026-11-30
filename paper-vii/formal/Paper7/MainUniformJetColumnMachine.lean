import Paper7.MainUniformJetSeedMachine

/-! Every multiply/accumulate pair is emitted by a single ordinary writer.
The padding uses actual zero gates and the running sum uses binary addresses. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation.Writer.Cell
open Postfix Dag NativeDfsControl NativeDfsControl.Files Numbers

abbrev Item:=Σp:Cell,Fin p.J
def src (z:Item):Word:=pair z.1.file (tally z.2.val)
theorem raw:Computes src (file∘Sigma.fst):=(copy src).computes.first
theorem index_:N src (fun z=>z.2.val):=(copy src).computes.second
def termRow (p:Cell) (h:ℕ):Row:=⟨true,(factors p.W p.i p.t p.k h).1,(factors p.W p.i p.t p.k h).2⟩
def pairRows (p:Cell) (h:ℕ):List Row:=[termRow p h,Column.accum (anchor p.J p.i p.k.val) h]
def batch (p:Cell) (n:ℕ):List Row:=(List.range n).flatMap (pairRows p)
theorem column_data (p:Cell) (n:ℕ):Column.rows (seed p.W p.i p.t p.k) (fun h=>(factors p.W p.i p.t p.k h).1)
    (fun h=>(factors p.W p.i p.t p.k h).2) (anchor p.J p.i p.k.val) n=(seed p.W p.i p.t p.k)::batch p n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Column.rows,ih];simp only [batch,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.cons_append];rfl

theorem accum_:Computes src (fun z=>(Column.accum (anchor z.1.J z.1.i z.1.k.val) z.2.val).bytes z.1.B):=by
  have n:=raw.then_ (orders.reindex Sigma.fst);have tok:=raw.then_ (at_.reindex Sigma.fst);have col_:=raw.then_ (coord.reindex Sigma.fst)
  have ptr:=raw.then_ (pointer.reindex Sigma.fst)
  have a:=anchor_ n tok col_;have two:=Numbers.mul (const src 2) index_
  have fit (z:Item):anchor z.1.J z.1.i z.1.k.val+(2*z.2.val+1)<2^z.1.B:=by
    have small:2*z.2.val+1<line z.1.J:=by unfold line;have h:=z.2.isLt;omega
    have top:=Rectangle.behind z.1.k.isLt small (base z.1.J z.1.i)
    exact top.trans_le ((base_next z.1.J z.1.i).symm ▸ z.1.room)
  have first:=gate_ ptr (plus a two) (fun z=>by have h:=fit z;change anchor z.1.J z.1.i z.1.k.val+2*z.2.val < 2^z.1.B;omega)
  have second:=gate_ ptr (plus a (plus two (const src 1))) fit
  exact record_ (fun _=>false) _ _ (constant src [false]).computes first second

abbrev IsOp:={z:Item//tokIsOp z.1.t=true}
def oc (x:IsOp):Op:=⟨x.val.1,x.property⟩
theorem mul_op:Computes (src∘Subtype.val (p:=fun z:Item=>tokIsOp z.1.t=true)) (fun x=>(termRow x.val.1 x.val.2.val).bytes x.val.1.B):=by
  let v:IsOp→Item:=Subtype.val;let s:=src∘v
  have old:=raw.reindex v
  have field_ (j:Fin 5):N s (fun x=>(x.val.1.dims j)):=old.then_ ((get j).reindex (fun x:IsOp=>x.val.1))
  have o:Computes s (fun x=>pair [mode x.val.1.t] (tally (rightN x.val.1.t))):=old.then_ (op_data.reindex oc)
  have ptr:N s (fun x=>x.val.1.B):=field_ 2
  have n:N s (fun x=>x.val.1.J):=field_ 0
  have tok:N s (fun x=>x.val.1.i):=field_ 3
  have col_:N s (fun x=>x.val.1.k.val):=field_ 4
  have h:=index_.reindex v
  have left:=gate_ ptr (reg_ n (minus tok (plus o.second (const s 1))) h) (fun x=>x.val.1.bound _ x.val.2)
  let jj:=fun x:IsOp=>(⟨x.val.1.k.val-x.val.2.val,(Nat.sub_le _ _).trans_lt x.val.1.k.isLt⟩:Fin x.val.1.J)
  have right:=gate_ ptr (reg_ n (minus tok (const s 1)) (minus col_ h)) (fun x=>x.val.1.bound _ (jj x))
  have row:=record_ (fun _=>true) _ _ (constant s [true]).computes left right
  have zeroBytes:=old.then_ (literal.reindex (fun x:IsOp=>x.val.1))
  have zr:=record_ (b:=fun x:IsOp=>x.val.1.B) (fun _=>true) (fun x=>zero x.val.1.W) (fun x=>zero x.val.1.W) (constant s [true]).computes zeroBytes zeroBytes
  have small:=lt_ h (plus col_ (const s 1))
  apply (Loops.choose o.first (Loops.choose small row zr) zr).congr;intro x
  change _=(termRow x.val.1 x.val.2.val).bytes _;unfold termRow
  conv_rhs=>rw [isOp _ x.property]
  dsimp only [Function.comp_apply,v,jj];cases mode x.val.1.t <;>simp only [Bool.false_eq_true,if_false,if_true,factors,decide_eq_true_eq,Nat.lt_succ_iff]
  split_ifs <;>rfl

theorem mul_:Computes src (fun z=>(termRow z.1 z.2.val).bytes z.1.B):=by
  have data:=raw.then_ (data_.first.reindex Sigma.fst)
  apply PermissionBridgeOrdinary.cases_file src (fun z=>(termRow z.1 z.2.val).bytes z.1.B) (fun z=>tokIsOp z.1.t) data _ mul_op
  let X:={z:Item//tokIsOp z.1.t=false};let v:X→Item:=Subtype.val
  have zr:Computes (src∘v) (fun x=>(zero x.val.1.W).bytes x.val.1.B):=(raw.reindex v).then_ (literal.reindex (fun x:X=>x.val.1))
  apply (record_ (fun _=>true) _ _ (constant (src∘v) [true]).computes zr zr).congr;intro x
  change _=(termRow x.val.1 x.val.2.val).bytes _;unfold termRow
  conv_rhs=>rw [isLeaf _ x.property]
  rfl

theorem column_:Computes file (fun p=>(col p.W p.i p.t p.k).flatMap (Row.bytes p.B)):=by
  let f:=fun (p:Cell) (h:Fin p.J)=>(termRow p h.val).bytes p.B++(Column.accum (anchor p.J p.i p.k.val) h.val).bytes p.B
  have body:=Records.joined_ file J f orders (mul_.append accum_)
  apply (seed_.append body).congr;intro p
  change _=(Column.rows _ _ _ _ _).flatMap _
  rw [column_data];simp only [List.flatMap_cons]
  congr 1
  simp only [batch,←List.map_coe_finRange,List.flatMap_map,List.flatMap_assoc,List.ofFn_eq_map,f,pairRows,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact (List.flatMap_def ..).symm
end Paper7.MainUniform.JetCompilation.Writer.Cell
#print axioms Paper7.MainUniform.JetCompilation.Writer.Cell.column_
