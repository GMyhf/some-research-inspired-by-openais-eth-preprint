import Paper7.WilliamsLexListing

noncomputable section
namespace Paper7.WilliamsLex
open WilliamsHierarchy WilliamsTableau NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open CircuitLanguages CircuitLanguages.Preparation CountCompiler ReductionLanguages CircuitEncoding
def header (N a:ℕ) (x:Files.Word):Files.Word:=Files.pair (tally N) (Files.pair (tally a) (Files.pair x []))
theorem body (N a:ℕ) (x pre:Files.Word):header N a x++pre=Files.pair (tally N) (Files.pair (tally a) (Files.pair x pre)):=by
  simp [header,Files.pair,Relativized.Counter.Tagged.pairWord,List.append_assoc]
def span (p:WilliamsHierarchy.Program) (I:Instance):ℕ:=addrWidth p I.h I.d
def capacity (p:WilliamsHierarchy.Program) (I:Instance):ℕ:=2^(span p I)
structure Evidence (p:WilliamsHierarchy.Program) where
  I:Instance
  table:Fin (capacity p I)→Bool
  pre:Files.Word
  extra:Files.Word
namespace Evidence
variable {p:WilliamsHierarchy.Program}
def req (q:Evidence p):Files.Word:=header (capacity p q.I) q.I.exponent q.I.x++q.pre
def file (q:Evidence p):Files.Word:=Files.pair q.req (List.ofFn q.table++q.extra)
def raw (q:Evidence p):Files.Word:=List.ofFn q.table
def compiled (V:ReductionLanguages.Verifier) (q:Evidence p):Circuit (Fin (span p q.I)):=
  ExactWidth.instance_ V (CircuitLanguages.Fields.word q.raw) (span p q.I)
def instance_ (V:ReductionLanguages.Verifier) (q:Evidence p):Instance:=
  {q.I with code_:=ExplicitFile.word (q.compiled V)}
def wire (q:Evidence p):Wire p q.I.h q.I.d:=fun y=>q.table ⟨FiniteThreshold.number y,FiniteThreshold.number_lt y⟩
def valid (q:Evidence p):Prop:=Valid (CircuitLanguages.Fields.word q.I.x) (decodeTable q.I.time_room q.wire)
theorem fields:Computes (file (p:=p)) (fun q=>Files.pair (tally (capacity p q.I)) (Files.pair (tally q.I.exponent) (Files.pair q.I.x q.pre))):=
  (copy file).computes.first.congr (fun q=>body _ _ _ q.pre)
theorem cap:N (file (p:=p)) (fun q=>capacity p q.I):=fields.first
theorem exponent:N (file (p:=p)) (fun q=>q.I.exponent):=fields.second.first
theorem widths:N (file (p:=p)) (fun q=>span p q.I):=plus (plus exponent (const file 1))
    (plus (plus exponent (const file 2)) (const file (lanes p)))
theorem raw_file:Computes (file (p:=p)) raw:=by
  have candidate:Computes (file (p:=p)) (fun q=>List.ofFn q.table++q.extra):=(copy file).computes.second
  have cut:=splitAt_ (fun q:Evidence p=>List.ofFn q.table) extra (fun q=>tally (capacity p q.I)) (fun q=>by simp [tally])
  exact (cap.both candidate).then_ cut.computes.first
theorem compiled_file (V:ReductionLanguages.Verifier):Computes (file (p:=p)) (Instance.source∘instance_ V):=
  exponent.both (fields.second.second.first.both (listed_table V _ table widths raw_file))
theorem region_count:N (file (p:=p)) (fun q=>2^(q.I.h+q.I.d)):=by
  apply (quot cap (const (file (p:=p)) (2^lanes p)) (fun _=>Nat.two_pow_pos _)).congr
  intro q;apply congrArg tally
  change 2^(q.I.h+(q.I.d+lanes p))/2^lanes p=_
  rw [←Nat.add_assoc,pow_add,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
theorem prefix_file:SparseLogic.Test (file (p:=p)) (fun q=>q.raw.take q.pre.length=q.pre):=by
  have pre:Computes (file (p:=p)) Evidence.pre:=fields.second.second.second
  have eq_:=MeasurementVector.equal_ (split_file ((NativeValueOracle.Capped.totalize pre).length_.computes) raw_file).first pre
  exact eq_.congr (fun q=>by simp only [SparseLogic.same])
end Evidence
end Paper7.WilliamsLex
#print axioms Paper7.WilliamsLex.Evidence.compiled_file
#print axioms Paper7.WilliamsLex.Evidence.prefix_file
