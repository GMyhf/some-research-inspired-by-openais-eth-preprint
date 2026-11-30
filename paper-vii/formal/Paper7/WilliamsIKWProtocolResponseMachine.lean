import Paper7.WilliamsIKWProtocolResponses
import Paper7.WilliamsIKWTranscriptFields

/-! Each requested bit is obtained by running the supplied C1 on the actual
padded address. The same list of purported C1 bytes handles every query,
including malformed descriptions, by the total original tape evaluator. -/
noncomputable section
namespace Paper7.WilliamsIKW.SumCheck.Responses
open NativeDfsControl NativeDfsControl.Files NativeValueOracle MainUniform MainUniform.Numbers MainUniform.SumDispatch
open CircuitLanguages CircuitLanguages.Preparation CircuitEncoding ReductionLanguages NativeBinary WilliamsTableau
def offered (code : Files.Word) (R M k : ℕ) (pre : List ℤ) (b : Fin M) : Bool :=
  Evaluator.value code (ask R M k b.val pre)
def stated (code : Files.Word) (R M k : ℕ) (pre : List ℤ) := WordBits.integer (offered code R M k pre)
def answers (code : Files.Word) (R M k : ℕ) (pre : List ℤ) (j : Grid.Node R) := stated code R M k (pre++[Grid.point j])
def strategy (code:Files.Word) (R M:ℕ) : Strategy := fun k pre=>Grid.interpolant (answers code R M k pre)
theorem good (p:Base) (C:Circuit (Fin (arity p.R p.M))) (true_ : ∀a:Argument p.R p.M,
    C.eval a.pins=WordBits.digit p.M (total (Compact.expr p.q) a.pre a.k) a.b) (pre:List ℤ) (k:ℕ)
    (time:pre.length+k=p.R) (h:ℕ) (prec:p.M=h+2) (z:Precision.Fits (total (Compact.expr p.q) pre k) h) :
    stated (ExplicitFile.word C) p.R p.M k pre=total (Compact.expr p.q) pre k := by
  have hit (b:Fin p.M) : offered (ExplicitFile.word C) p.R p.M k pre b=WordBits.digit p.M (total (Compact.expr p.q) pre k) b := by
    let a:Argument p.R p.M:=⟨k,pre,time,b⟩
    have read_:=Evaluator.correct C a.pins
    rw [a.spelled] at read_
    exact read_.trans (true_ a)
  unfold stated;rw [funext hit]
  exact (congrArg (fun u=>WordBits.integer (WordBits.digit u (total (Compact.expr p.q) pre k))) prec).trans (WordBits.exact_ h _ z)

theorem pin_file {α:Type} {s:α→Files.Word} {R M k b:α→ℕ} {pre:α→List ℤ}
    (rounds:N s R) (short:N s M) (steps:N s k) (idx:N s b) (prior:Computes s (fun x=>Sample.bytes (M x) (pre x))) :
    Computes s (fun x=>ask (R x) (M x) (k x) (b x) (pre x)) := by
  have size_:N s (fun x=>arity (R x) (M x)) :=
    plus (plus (plus (mul (const s 2) rounds) (mul (const s 4) short)) (mul (mul (const s 2) rounds) short)) (const s 4)
  exact Transcript.packed_file size_ steps (idx.both prior)

theorem offered_file {α:Type} {s c:α→Files.Word} {R M k:α→ℕ} {pre:α→List ℤ}
    (code:Computes s c) (rounds:N s R) (short:N s M) (steps:N s k)
    (prior:Computes s (fun x=>Sample.bytes (M x) (pre x))) :
    Computes s (fun x=>List.ofFn (offered (c x) (R x) (M x) (k x) (pre x))) := by
  let row_:=key s (n:=M)
  have old:=source s M
  have addr:=pin_file (old.then_ (rounds.reindex Sigma.fst)) (old.then_ (short.reindex Sigma.fst))
    (old.then_ (steps.reindex Sigma.fst)) (SumDispatch.ordinal s M) (old.then_ (prior.reindex Sigma.fst))
  have bits:=Evaluator.apply_ (old.then_ (code.reindex Sigma.fst)) addr
  apply (Records.joined_ s M (fun x i=>[offered (c x) (R x) (M x) (k x) (pre x) i]) short bits).congr
  intro x
  change (List.ofFn (List.singleton ∘ offered (c x) (R x) (M x) (k x) (pre x))).flatten=_
  rw [←List.map_ofFn,←List.flatMap_def];exact List.flatMap_singleton' _
theorem stated_file {α:Type} {s c:α→Files.Word} {R m k W:α→ℕ} {pre:α→List ℤ}
    (code:Computes s c) (rounds:N s R) (short:N s m) (steps:N s k) (wide:N s W)
    (prior:Computes s (fun x=>Sample.bytes (m x+1) (pre x))) :
    Words.Out s W (fun x=>stated (c x) (R x) (m x+1) (k x) (pre x)) :=
  WordBits.extend_ _ short wide (offered_file code rounds (plus short (const s 1)) steps prior)

theorem answers_file {α:Type} {s c:α→Files.Word} {R m k W:α→ℕ} {pre:α→List ℤ}
    (code:Computes s c) (rounds:N s R) (short:N s m) (steps:N s k) (wide:N s W)
    (fit:∀x,R x<2^(m x+1)) (prior:Computes s (fun x=>Sample.bytes (m x+1) (pre x))) :
    Words.Out (Grid.Machine.row s R) (W∘Sigma.fst) (fun i=>answers (c i.1) (R i.1) (m i.1+1) (k i.1) (pre i.1) i.2) := by
  have old:=source s (fun x=>R x+1)
  have size_:=old.then_ ((plus short (const s 1)).reindex Sigma.fst)
  have j:=Words.nat_word _ _ (fun i:Grid.Machine.Rows R=>i.2.val)
    (fun i=>(Nat.le_of_lt_succ i.2.isLt).trans_lt (fit i.1)) size_ (SumDispatch.ordinal s _)
  have data_:=((old.then_ (prior.reindex Sigma.fst)).append j).congr (other:=fun i:Grid.Machine.Rows R=>
    Sample.bytes (m i.1+1) (pre i.1++[Grid.point i.2])) (fun i=>by simp only [Sample.bytes,List.flatMap_append,List.flatMap_singleton];rfl)
  exact stated_file (old.then_ (code.reindex Sigma.fst)) (old.then_ (rounds.reindex Sigma.fst)) (old.then_ (short.reindex Sigma.fst))
    (old.then_ (steps.reindex Sigma.fst)) (old.then_ (wide.reindex Sigma.fst)) data_

theorem challenge_bank {α:Type} {s:α→Files.Word} {Q k w:α→ℕ} (v:(x:α)→Fin (k x)→Fin (Q x))
    (positive:∀x,0<Q x) (room:∀x,Q x≤2^w x) (q:N s Q) (count:N s k) (wide:N s w)
    (raw:Computes s (fun x=>Transcript.bytes (Q x) (List.ofFn (v x)))) :
    Computes s (fun x=>Sample.bytes (w x) ((List.ofFn (v x)).map (fun z=>(z.val:ℤ)))) := by
  have old:=source s k
  have values_:=Transcript.read_row (fun i:Item k=>v i.1) Sigma.snd (fun i=>positive i.1)
    (old.then_ (q.reindex Sigma.fst)) (SumDispatch.ordinal s k) (old.then_ (raw.reindex Sigma.fst))
  have words:=Words.nat_word _ _ (fun i:Item k=>(v i.1 i.2).val) (fun i=>(v i.1 i.2).isLt.trans_le (room i.1))
    (old.then_ (wide.reindex Sigma.fst)) values_
  apply (Records.joined_ s k (fun x i=>encode (w x) (((v x i).val:ℤ):FinitePrecision.Word (w x))) count words).congr
  intro x;simp only [Sample.bytes,List.flatMap_def,List.map_ofFn,Function.comp_def]
end Paper7.WilliamsIKW.SumCheck.Responses
#print axioms Paper7.WilliamsIKW.SumCheck.Responses.good
#print axioms Paper7.WilliamsIKW.SumCheck.Responses.answers_file
