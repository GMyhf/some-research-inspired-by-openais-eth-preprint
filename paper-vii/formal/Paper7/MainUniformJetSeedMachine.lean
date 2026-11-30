import Paper7.MainUniformJetRowMachine

/-! The first gate of a coefficient column really selects its leaf argument
or its two addition inputs from the framed token on the work tape. -/
noncomputable section
namespace Paper7.MainUniform.JetCompilation.Writer
open Postfix Dag NativeDfsControl NativeDfsControl.Files Numbers

structure Cell where
  J : ℕ
  W : ℕ
  B : ℕ
  m : ℕ
  i : ℕ
  k : Fin J
  t : Token J
  width : 2≤W
  room : base J (i+1)≤2^B
  good : TokenOK B W m i t
namespace Cell
def dims (p:Cell):Fin 5→ℕ:=![p.J,p.W,p.B,p.i,p.k.val]
def file (p:Cell):Word:=pair (tuple p.dims) p.t.file
theorem get (j:Fin 5):N file (fun p=>p.dims j):=(copy file).computes.first.then_ (tuple_field dims j).computes
theorem orders:N file J:=get 0
theorem width_:N file W:=get 1
theorem pointer:N file B:=get 2
theorem at_:N file i:=get 3
theorem coord:N file (fun p=>p.k.val):=get 4
theorem literal:Computes file (fun p=>(zero p.W).bytes p.B):=zero_ width_ (fun p=>lt_of_lt_of_le (by decide:0<2) p.width)
theorem data_:Computes file (fun p=>pair [tokIsOp p.t] (tokPayload p.t)):=(copy file).computes.second.congr (fun p=>tokTag p.t)
abbrev Leaf:={p:Cell//tokIsOp p.t=false}
abbrev Op:={p:Cell//tokIsOp p.t=true}
def leaf:Leaf→Cell:=Subtype.val
def op:Op→Cell:=Subtype.val

theorem leaf_arg:Computes (file∘leaf) (fun x=>(vector x.val.t x.val.k).file):=by
  let f:=fun x:Leaf=>List.ofFn (Arg.file∘vector x.val.t)
  let j:=fun x:Leaf=>(⟨x.val.k.val,by simpa only [f,List.length_ofFn] using x.val.k.isLt⟩:Fin (f x).length)
  have data:Computes (file∘leaf) (fun x=>Records.serial (f x)):=(data_.second.reindex leaf).congr (fun x=>leafBytes _ x.property)
  apply (Records.get_ (file∘leaf) f j data (coord.reindex leaf)).congr
  intro x;simp only [f,j,List.getElem_ofFn,Function.comp_apply]
theorem leaf_seed:Computes (file∘leaf) (fun x=>(seed x.val.W x.val.i x.val.t x.val.k).bytes x.val.B):=by
  let a:=fun x:Leaf=>vector x.val.t x.val.k
  have safe (x:Leaf):(a x).dag.fits x.val.B x.val.W:=by
    have h:=x.val.good;rw [isLeaf _ x.property] at h;exact (h x.val.k).1
  have v:=arg_ (B∘leaf) a (W∘leaf) (pointer.reindex leaf) leaf_arg safe
  apply (record_ (b:=B∘leaf) (fun _=>false) (fun x=>(a x).dag) (fun x=>zero x.val.W) (constant _ [false]).computes v (literal.reindex leaf)).congr
  intro x;change _=(seed _ _ _ _).bytes _;conv_rhs=>rw [isLeaf _ x.property]
  rfl

theorem op_data:Computes (file∘op) (fun x=>pair [mode x.val.t] (tally (rightN x.val.t))):=
  (data_.second.reindex op).congr (fun x=>opBytes _ x.property)

theorem bound (p:Cell) (d:ℕ) (j:Fin p.J):reg p.J (p.i-d) j.val<2^p.B:=
  (reg_below (Nat.lt_succ_of_le (Nat.sub_le p.i d)) j.isLt).trans_le p.room

theorem op_seed:Computes (file∘op) (fun x=>(seed x.val.W x.val.i x.val.t x.val.k).bytes x.val.B):=by
  let s:=file∘op;let b:=B∘op
  have leftID:=minus (at_.reindex op) (plus op_data.second (const s 1))
  have rightID:=minus (at_.reindex op) (const s 1)
  have left:=gate_ (pointer.reindex op) (reg_ (orders.reindex op) leftID (coord.reindex op)) (fun x=>x.val.bound _ x.val.k)
  have right:=gate_ (pointer.reindex op) (reg_ (orders.reindex op) rightID (coord.reindex op)) (fun x=>x.val.bound _ x.val.k)
  have add_:=record_ (b:=b) (fun _=>false) _ _ (constant s [false]).computes left right
  have z:=literal.reindex op
  have zeroRow:=record_ (b:=b) (fun _=>false) (fun x=>zero x.val.W) (fun x=>zero x.val.W) (constant s [false]).computes z z
  apply (Loops.choose op_data.first zeroRow add_).congr;intro x
  change _=(seed _ _ _ _).bytes _;conv_rhs=>rw [isOp _ x.property]
  cases mode x.val.t <;>simp only [Bool.false_eq_true,if_false,if_true,seed]
  all_goals rfl

theorem seed_:Computes file (fun p=>(seed p.W p.i p.t p.k).bytes p.B):=
  PermissionBridgeOrdinary.cases_file file _ (fun p=>tokIsOp p.t) data_.first leaf_seed op_seed
end Cell
end Paper7.MainUniform.JetCompilation.Writer
#print axioms Paper7.MainUniform.JetCompilation.Writer.Cell.seed_
