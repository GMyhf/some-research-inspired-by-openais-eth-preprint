import Paper7.NativeValueBirthFile
import Paper7.NativeDfsPolynomialChoice

/-! The actual nonadaptive O1 questions remain available to an outer
counting verifier. Ordinary answer bits use a fixed zero-input Boolean
DAG whose single accepting empty assignment is checked in the kernel. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages

def OneRound {α:Type} (A:Files.Word→Bool) (src out:α→Files.Word):Prop:=
  ∃calls:α→List Files.Word,Computes src (fun a=>Scratch.Map.records (calls a)) ∧ ∀a,(calls a).map A=out a

theorem OneRound.runs {α:Type} {A:Files.Word→Bool} {src out:α→Files.Word} (h:OneRound A src out):Relative A src out:=by
  obtain ⟨calls,made,same⟩:=h
  exact (batch made A).congr same

theorem OneRound.congr {α:Type} {A:Files.Word→Bool} {src u v:α→Files.Word}
    (h:OneRound A src u) (eq:∀a,u a=v a):OneRound A src v:=by
  obtain ⟨calls,made,same⟩:=h;exact ⟨calls,made,fun a=>(same a).trans (eq a)⟩

theorem OneRound.reindex {α β:Type} {A:Files.Word→Bool} {src out:α→Files.Word}
    (h:OneRound A src out) (f:β→α):OneRound A (src∘f) (out∘f):=by
  obtain ⟨calls,made,same⟩:=h;exact ⟨calls∘f,made.reindex f,fun a=>same (f a)⟩

theorem OneRound.before {α:Type} {A:Files.Word→Bool} {src mid out:α→Files.Word}
    (p:Computes src mid) (h:OneRound A mid out):OneRound A src out:=by
  obtain ⟨calls,made,same⟩:=h;exact ⟨calls,p.then_ made,same⟩

def oneCircuit:NativeBoolean.Description:=⟨0,1,[.constant true]⟩
def truth (b:Bool):Files.Word:=if b then CountBits.address (NativeBoolean.BinaryCode.query oneCircuit) 0 else []

theorem constant_answers (O:Input→ℕ) (standard:CountCompiler.IsCount O) (b:Bool):
    CountBits.oracle O (truth b)=b:=by
  cases b with
  | false=>rfl
  | true=>
    have legal:NativeBoolean.Valid (NativeBoolean.Evaluation.base oneCircuit.inputs) oneCircuit.body:=by
      change ∀j:Fin 1,NativeBoolean.Op.Within _ ([(.constant true:NativeBoolean.Op)].get j)
      intro j;fin_cases j;trivial
    have cnt:CountCompiler.BooleanDAG.count 0 [.constant true]=1:=by
      let eqv:{x:Fin 0→Bool//CountCompiler.BooleanDAG.eval 0 [.constant true] x=true}≃(Fin 0→Bool):=
        {toFun:=Subtype.val,invFun:=fun x=>⟨x,rfl⟩,left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
      exact (Nat.card_congr eqv).trans (by simp)
    change CountBits.oracle O (CountBits.address _ 0)=true
    rw [CountBits.answered,standard oneCircuit rfl legal]
    change (CountCompiler.BooleanDAG.count 0 [.constant true]).testBit 0=true
    rw [cnt];rfl

theorem OneRound.ordinary {α:Type} {src out:α→Files.Word} (O:Input→ℕ) (std:CountCompiler.IsCount O)
    (h:Computes src out):OneRound (CountBits.oracle O) src out:=by
  let calls:=fun a=>(out a).map truth
  have run_:Computes src (fun a=>(out a).flatMap (fun b=>Scratch.Map.record (truth b))):=
    h.then_ (substitute out (fun b=>Scratch.Map.record (truth b))).computes
  refine ⟨calls,run_.congr (fun a=>by simp only [calls,Scratch.Map.records,List.flatMap_map]),?_⟩
  intro a
  simp only [calls,List.map_map]
  exact (List.map_congr_left (fun b _=>constant_answers O std b)).trans (List.map_id _)

theorem packet_questions (O:Input→ℕ) (standard:CountCompiler.IsCount O):
    OneRound (CountBits.oracle O) Request.file Request.value:=by
  obtain ⟨C,e,correct⟩:=correct_query O standard
  refine ⟨Request.questions C e,matrix_questions C e,?_⟩
  intro a
  simp only [Request.questions,List.map_flatMap,Request.value,PermissionCoordinateInput.xBlock,PermissionCoordinateInput.words]
  apply List.flatMap_congr;intro j hj
  have hit:j<a.b.ell*(a.b.n+1):=List.mem_range.mp hj
  let u:Fin a.b.ell:=⟨a.row j,(Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).2 hit⟩
  let v:Fin (a.b.n+1):=⟨a.col j,Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  change (queries (a.b.query C e u.val v.val) a.b.p a.w).map (CountBits.oracle O)=
    NativeBinary.encode a.w (a.b.array a.w u.val v.val)
  rw [observed O _ _ _ a.le_,correct a.b u v,a.b.later_coord a.w u v]

theorem named_questions (O:Input→ℕ) (standard:CountCompiler.IsCount O):
    OneRound (CountBits.oracle O) Named.file (fun a=>a.job.result):=by
  have closed:OneRound (CountBits.oracle O) Later.source Later.result:=
    (OneRound.before lifted_file.computes ((packet_questions O standard).reindex Later.request)).congr Later.actual
  exact (OneRound.before named_file.computes (closed.reindex Named.later)).congr (fun _=>rfl)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.named_questions
