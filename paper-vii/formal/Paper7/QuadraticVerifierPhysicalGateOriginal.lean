import Paper7.QuadraticVerifierPhysicalGatePipeline

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open CircuitEncoding NativeBinary CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def canonical (W G T B : Term k):Board k:=
  let first_:=((.constant 3:Term k).times B).plus (.constant 1)
  let output:=first_.plus (G.times (stepWidth B))
  let names_:=output.plus B
  ⟨W,G,T,B,first_,output,names_,names_.plus (T.times B)⟩
def scratchAt (e : Board k):=e.matrix_.plus (e.T.times e.G)
def readLabels (e : Board k):=matrix e.T e.G e.B e.names_ e.matrix_
def firstPass (e : Board k):Family k:=.seq (readLabels e) (realize e (scratchAt e))

structure Source.Fields (s : Source w g) (e : Board k) (v : Fin k→ℕ) (m : ℤ→Bool):Prop where
  table_ : view m (e.first_.eval v) (g*(6+2*e.B.eval v))=Code.block (e.B.eval v) (table s.program (fun _=>none))
  output : ExplicitAddress.numeric m (e.output.eval v) (e.B.eval v)=w+s.output.val
  labels : ∀i<e.T.eval v,ExplicitAddress.numeric m (e.names_.eval v+i*e.B.eval v) (e.B.eval v)=name s.cut i

theorem sizes (W G T B : Term k) (v : Fin k→ℕ):
    let e:=canonical W G T B;let f:=3*B.eval v+1;let u:=f+G.eval v*(6+2*B.eval v);let a:=u+B.eval v
    e.first_.eval v=f ∧ e.output.eval v=u ∧ e.names_.eval v=a ∧ e.matrix_.eval v=a+T.eval v*B.eval v ∧
    (scratchAt e).eval v=e.matrix_.eval v+T.eval v*G.eval v:=by
  simp only [canonical,scratchAt,Term.plus,Term.eval,Bin.eval,Term.times_value,stepWidth_value,and_self]

theorem canonical_fields (s : Source w g) (W G T B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (w_ : W.eval v=w) (g_ : G.eval v=g) (t_ : T.eval v=SelectedIndex.count s.cut) (bits : B.eval v=Code.width w g)
    (read_ : agree (file s.program s.output s.cut).length m (memory (file s.program s.output s.cut))):
    let e:=canonical W G T B
    s.Dimensions e v ∧ e.Fits v ((scratchAt e).eval v) ∧ s.Fields e v m:=by
  let e:=canonical W G T B;let raw:=memory (file s.program s.output s.cut)
  obtain ⟨first_,out,names_,mat,end_⟩:=sizes W G T B v
  obtain ⟨table_,output,labels,len⟩:=structure_ s.program s.output s.cut
  have cap:=Code.room w g
  have ss:s.Dimensions e v:=⟨w_,g_,t_,by change w+g≤2^(B.eval v);rw [bits];omega⟩
  have one:e.first_.eval v=header w g:=by rw [first_,bits];rfl
  have two:e.output.eval v=header w g+g*(6+2*Code.width w g):=by rw [out,g_,bits];rfl
  have three:e.names_.eval v=bytes w g:=by rw [names_,g_,bits];unfold bytes;omega
  have four:e.matrix_.eval v=(file s.program s.output s.cut).length:=by rw [mat,g_,bits,t_,len];unfold bytes;omega
  have limit_:e.first_.eval v+e.G.eval v*(6+2*e.B.eval v)≤e.matrix_.eval v ∧ e.output.eval v+e.B.eval v≤e.matrix_.eval v ∧
      e.names_.eval v+e.T.eval v*e.B.eval v≤e.matrix_.eval v:=by
    change (canonical W G T B).first_.eval v+G.eval v*(6+2*B.eval v)≤_ ∧ _+B.eval v≤_ ∧ _+T.eval v*B.eval v≤_
    rw [first_,out,names_,mat];omega
  have fence:e.matrix_.eval v≤(scratchAt e).eval v:=by change e.matrix_.eval v≤e.matrix_.eval v+(e.T.times e.G).eval v;exact Nat.le_add_right _ _
  refine ⟨ss,⟨limit_.1.trans fence,limit_.2.1.trans fence,limit_.2.2.trans fence,by exact Nat.le_of_eq end_.symm⟩,?_⟩
  have source_:agree (e.matrix_.eval v) m raw:=four ▸ read_
  constructor
  · have data:=view_stable (e.first_.eval v) (g*(6+2*B.eval v)) (e.matrix_.eval v) raw m source_ (g_ ▸ limit_.1)
    change view m (e.first_.eval v) (g*(6+2*B.eval v))=Code.block (B.eval v) (table s.program (fun _=>none))
    rw [data,one,bits];exact table_
  · change ExplicitAddress.numeric m (e.output.eval v) (B.eval v)=_
    rw [ExplicitStack.number_stable (e.output.eval v) (B.eval v) _ m raw source_ limit_.2.1,two,bits];exact output
  · intro i hi;change ExplicitAddress.numeric m (e.names_.eval v+i*B.eval v) (B.eval v)=_
    rw [ExplicitStack.number_stable (e.names_.eval v+i*B.eval v) (B.eval v) _ m raw source_ ((limit _ _ _ _ hi).trans limit_.2.2),three,bits]
    exact labels i (hi.trans_eq t_)

theorem prepared (W G T B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (w_ : W.eval v=w) (g_ : G.eval v=g) (t_ : T.eval v=SelectedIndex.count s.cut) (bits : B.eval v=Code.width w g)
    (read_ : agree (file s.program s.output s.cut).length m (memory (file s.program s.output s.cut))):
    let e:=canonical W G T B;let out:=rows 0 m ((firstPass e).rows v)
    Bank out (s.rows.length*polyCells s.dimension) 0 s.rows:=by
  let e:=canonical W G T B;let q:=scratchAt e;let after:=rows 0 m ((readLabels e).rows v)
  obtain ⟨dim,fit,old⟩:=canonical_fields s W G T B v m w_ g_ t_ bits read_
  obtain ⟨h,o,a,mat,_⟩:=sizes W G T B v
  have room : e.names_.eval v+e.T.eval v*e.B.eval v≤e.matrix_.eval v:=by change (canonical W G T B).names_.eval v+T.eval v*B.eval v≤_;rw [a,mat]
  have source:=matrix_values e.T e.G e.B e.names_ e.matrix_ v m (name s.cut) room old.labels
  have first_:e.first_.eval v+g*(6+2*B.eval v)≤e.matrix_.eval v:=by rw [h,mat,g_];omega
  have out:e.output.eval v+B.eval v≤e.matrix_.eval v:=by rw [o,mat];omega
  have init:s.Loaded e v after:=⟨(view_stable _ _ _ _ _ source.2 first_).trans old.table_,
    (ExplicitStack.number_stable _ _ _ _ _ source.2 out).trans old.output,
    fun i hi=>(ExplicitStack.number_stable _ _ _ _ _ source.2 ((limit _ _ _ _ hi).trans room)).trans (old.labels i hi),source.1⟩
  change Bank (rows 0 m ((Family.seq (readLabels e) (realize e q)).rows v)) _ _ _
  simpa only [Family.rows,rows_append] using realize_rows e q v after s dim fit init

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.prepared
