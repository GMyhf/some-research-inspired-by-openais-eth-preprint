import Paper7.NormalBarrierBinaryPathRows
import Paper7.NormalBarrierSparseWalshCITapeSeedProduct
import Paper7.NativeValueChoiceBudgets
import Paper7.NativeValueWordCompare

/-! The literal block entry is an ordinary, uniformly charged file
transformation. The machine creates the appropriate basis vector,
scans the actual enabled field words, and reads the requested bit. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Rows
open QuadraticVerifier QuotientRecovery QuotientRecovery.BinaryBasis BinaryModulus
open RankReduction.Tape (bit)
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf NativeBinary
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

def Query.source (q:Query):Word:=pair (RawTape.bits q.g)
  (pair (FoldFiles.frames q.entries) (pair (tally q.i) (tally q.j)))
def Query.row (q:Query) (j:ℕ):=advance q.g (q.factors.take j) q.i
def Query.state_ (q:Query) (j:ℕ):=pair (RawTape.bits q.g) (RawTape.bits (q.row j))
def present {a:Type} {s:a→Word} {u v:a→Word} (x:Prints s u) (y:Prints s v):Prints s (fun p=>[decide (u p=v p)]):=
  (x.both y).then_ (WordCompare.equal.reindex (fun p=>(u p,v p)))
theorem tallyEq (i j:ℕ):tally i=tally j ↔ i=j:=by
  constructor
  · intro eq_;simpa only [tally,List.length_replicate] using congrArg List.length eq_
  · exact congrArg tally

theorem unit_file {α:Type} {src:α→Word} {d i:α→ℕ}
    (bytes:Prints src (fun a=>tally (d a+1))) (position:Prints src (fun a=>tally (i a))):
    Prints src (fun a=>RawTape.bits (oneAt (d a) (i a))):=by
  let site:=fun a:α=>(d a+1)
  let ask:=fun z:Σa,Fin (site a)=>pair (src z.1) (tally z.2.val)
  have test:=present (copy ask).second ((copy ask).first.then_ (position.reindex Sigma.fst))
  have cell:Prints ask (fun z=>[bit (entry (oneAt (d z.1) (i z.1)) z.2)]):=by
    apply test.congr;intro z
    simp only [Function.comp_apply]
    simp only [oneAt,entry_packed,tallyEq]
    by_cases eq_:z.2.val=i z.1 <;>simp [bit,eq_]
  apply (ChoiceGrid.collect src site (fun a j=>[bit (entry (oneAt (d a) (i a)) j)]) bytes cell).congr
  intro a;rw [←List.map_eq_flatMap,←List.ofFn_eq_map];rfl

abbrev Live:=FoldFiles.Live Query.entries
def picked (p:Live):Bool×Row (p.1.d+1):=p.1.factors[p.2.val]'(by simpa [Query.entries] using p.2.isLt)
theorem fold_step:Computes (FoldFiles.ask Query.entries Query.state_) (FoldFiles.got Query.entries Query.state_):=by
  let src:=FoldFiles.ask Query.entries Query.state_
  have head:Prints src (fun p=>Query.atom (picked p)):=(copy src).first.congr (by intro p;simp [Query.entries,picked])
  have g:Prints src (fun p=>RawTape.bits p.1.g):=(copy src).second.first
  have r:Prints src (fun p=>RawTape.bits (p.1.row p.2.val)):=(copy src).second.second
  have product:=SparseWalshCI.TapeSeed.mult g r head.second
  have action:=MaskFile.choose head.first product r
  apply (g.both action).computes.congr;intro p
  have fit:p.2.val<p.1.factors.length:=by simpa [Query.entries] using p.2.isLt
  change Files.pair _ (if (picked p).1 then _ else _)=Files.pair _ (RawTape.bits (p.1.row (p.2.val+1)))
  have after_:p.1.row (p.2.val+1)=next p.1.g (p.1.row p.2.val) (picked p):=by
    change List.foldl _ _ (p.1.factors.take (p.2.val+1))=_
    rw [List.take_succ_eq_append_getElem fit,List.foldl_append]
    rfl
  rw [after_]
  cases eq_:(picked p).1 <;>simp [next,eq_]

theorem folded:Prints Query.source (fun q=>RawTape.bits (advance q.g q.factors q.i)):=by
  have g:= (copy Query.source).first
  have dim:Prints Query.source (fun q=>tally (q.d+1)):=g.length_.congr (fun q=>congrArg tally (RawTape.bits_length q.g))
  have init:= unit_file dim (copy Query.source).second.second.first
  have setup:Computes Query.source (FoldFiles.base Query.entries Query.state_):=
    ((copy Query.source).second.first.both (g.both init)).computes
  have run:=FoldFiles.polynomial Query.entries Query.state_ fold_step 1 1 (by
    intro q j _;change (pair _ (RawTape.bits (q.row j))).length≤1*((pair _ (pair _ (RawTape.bits (q.row 0)))).length+1)^1
    simp only [NativeDfsLeaf.Product.pair_size,RawTape.bits_length,pow_one,one_mul];omega)
  apply Capped.totalize;apply (setup.then_ run).second.congr
  intro q;simp [Query.row,Query.entries]

theorem readDefault {α:Type} {src text_:α→Word} {at_:α→ℕ} (data_:Prints src text_)
    (pos:Prints src (fun a=>tally (at_ a))):Prints src (fun a=>[(text_ a)[at_ a]?.getD false]):=by
  let ns:=fun a:α=>fun _:Fin 1=>at_ a
  have input:=Files.frame src (by decide:1≤252) ns text_ (fun _=>pos) data_
  obtain ⟨D,o,f,A,e,clock,written⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 1) (by decide) (.var 0) (.constant 1)
  apply input.raw clock;intro a;apply (written (ns a) (text_ a)).trans
  change [memory (text_ a) (at_ a:ℤ)]=_
  have nonnegative:¬(at_ a:ℤ)<0:=by omega
  simp only [memory,WordSimulation.MultiTape.Streaming.sym,if_neg nonnegative,Int.toNat_natCast]

theorem ordinary:Prints Query.source (fun q=>[q.value]):=
  readDefault folded (copy Query.source).second.second.second
end Paper7.NormalBarrier.BinaryPath.Rows
#print axioms Paper7.NormalBarrier.BinaryPath.Rows.folded
#print axioms Paper7.NormalBarrier.BinaryPath.Rows.ordinary
