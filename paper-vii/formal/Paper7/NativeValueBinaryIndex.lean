import Paper7.NativeValueRawCountCandidate

/-! Index a returned binary integer with an arbitrary binary index.
The scanner checks only positions in the actual result. A very large
index or a field with arbitrarily many leading zeros still takes time
polynomial in the two input files. -/
noncomputable section
namespace Paper7.NativeValueOracle.BinaryIndex
open NativeDfsControl NativeDfsControl.Files NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages CircuitEncoding.Code
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 1400000

def value (xs:Files.Word):ℕ:=FiniteThreshold.number xs.get
theorem field_val (w i:ℕ) (fit:i<2^w):value (field w i)=i:=by
  change FiniteThreshold.number (Fields.word (Fields.bits (⟨w,FiniteThreshold.digits w i⟩:Input))).2=i
  rw [Fields.word_bits];exact FiniteThreshold.number_digits _ _ fit
theorem own (xs:Files.Word):field xs.length (value xs)=xs:=by
  change List.ofFn (FiniteThreshold.digits xs.length (value xs))=xs
  have h:=FiniteThreshold.number_injective xs.length (FiniteThreshold.number_digits xs.length (value xs) (FiniteThreshold.number_lt xs.get))
  exact (congrArg List.ofFn h).trans (List.ofFn_get xs)
theorem zero_lead (d:ℕ) (xs:Files.Word):value (List.replicate d false++xs)=value xs:=by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [List.replicate_succ,List.cons_append]
    change (if false=true then 2^(List.replicate d false++xs).length else 0)+value (List.replicate d false++xs)=_
    simpa only [Bool.false_eq_true,if_false,Nat.zero_add] using ih

abbrev Pair:=Files.Word×Files.Word
def source (p:Pair):Files.Word:=pair p.1 p.2
def padded (p:Pair):Files.Word:=List.replicate p.2.length false++p.1
abbrev At:=Σp:Pair,Fin p.2.length
def At.file (v:At):Files.Word:=pair (source v.1) (tally v.2.val)
def At.revpos (v:At):ℕ:=v.2.rev.val
def At.ok (v:At):Bool:=decide (v.revpos=value v.1.1)
def At.chunk (v:At):Files.Word:=if v.ok && v.1.2[v.2.val] then [true] else []

theorem match_at:Prints At.file (fun v=>[v.ok]):=by
  let p:=copy At.file
  have leading:Prints At.file (fun v=>List.replicate v.1.2.length false):=by
    apply (p.first.second.then_ (substitute _ (fun _=>[false]))).congr
    intro v;rw [←List.map_eq_flatMap,List.map_const']
  have code:Prints At.file (fun v=>padded v.1):=leading.append p.first.first
  have pos:Prints At.file (fun v=>tally v.revpos):=by
    apply ((p.first.second.length_.both p.second.successor).then_ (difference _ _)).congr;intro v
    simp only [tally,List.length_replicate];rfl
  have fits (v:At):v.revpos<2^(padded v.1).length:=by
    have len:v.1.2.length≤(padded v.1).length:=by simp [padded]
    exact v.2.rev.isLt.trans (len.trans_lt (Nat.lt_two_pow_self))
  have address:=binaryId At.file (fun v=>(padded v.1).length) At.revpos code.length_ pos fits
  apply ((address.both code).then_ (WordCompare.equal.reindex (fun v:At=>(field (padded v.1).length v.revpos,padded v.1)))).congr
  intro v;apply congrArg (fun b=>[b]);apply Bool.eq_iff_iff.mpr
  change decide (_=_)=true ↔ decide (_=_)=true;rw [decide_eq_true_eq,decide_eq_true_eq]
  have n:value (padded v.1)=value v.1.1:=zero_lead _ _
  constructor
  · intro eq;exact (field_val _ _ (fits v)).symm.trans ((congrArg value eq).trans n)
  · intro eq;change field (padded v.1).length v.revpos=padded v.1;rw [eq,←n,own]

theorem bit:Prints At.file (fun v=>[v.1.2[v.2.val]]):=by
  let p:=copy At.file
  let ns:=fun v:At=>fun _:Fin 1=>v.2.val
  have prepared:=frame At.file (by decide:1≤252) ns (fun v=>v.1.2) (fun _=>p.second) p.first.second
  obtain ⟨D,o,f,K,e,exec,actual⟩:=PermissionExposedSliceFile.ordinary (.empty:Family 1) (by decide) (.var 0) (.constant 1)
  apply prepared.raw exec;intro v;apply (actual (ns v) v.1.2).trans
  change [memory v.1.2 (↑v.2.val:ℤ)]=_;apply congrArg (fun b=>[b])
  change ((v.1.2[v.2.val]?).getD false)=_;rw [List.getElem?_eq_getElem v.2.isLt];rfl

theorem one:Prints At.file At.chunk:=by
  let chosen:=NativeDfsLeaf.MaskFile.choose bit (constant At.file [true]) (constant At.file [])
  apply (NativeDfsLeaf.MaskFile.choose match_at chosen (constant At.file [])).congr
  intro v;cases hm:v.ok <;>cases hb:v.1.2[v.2.val] <;>simp only [At.chunk,hm,hb,Bool.false_and,Bool.true_and,Bool.false_eq_true,if_false,if_true]

def chunks (p:Pair):Files.Word:=(List.finRange p.2.length).flatMap (fun j=>At.chunk ⟨p,j⟩)
theorem scanned:Prints source chunks:=by
  let f:=fun (p:Pair) (j:ℕ)=>if h:j<p.2.length then At.chunk ⟨p,⟨j,h⟩⟩ else []
  have item:Computes At.file (fun v=>f v.1 v.2.val):=one.computes.congr (fun v=>by simp only [f,dif_pos v.2.isLt])
  have made:=collected source (fun p=>p.2.length) f (copy source).second.length_ item
  apply (Capped.totalize made).congr;intro p;change (List.range p.2.length).flatMap (f p)=_
  rw [←List.map_coe_finRange,List.flatMap_map];apply List.flatMap_congr;intro i _;simp only [f,dif_pos i.isLt]

theorem seen (p:Pair):(chunks p).length≠0 ↔ ∃i:Fin p.2.length,i.rev.val=value p.1 ∧ p.2[i.val]=true:=by
  change ¬(chunks p).length=0↔_;rw [List.length_eq_zero_iff,chunks,List.flatMap_eq_nil_iff]
  push_neg;apply exists_congr;intro i
  simp only [List.mem_finRange,true_and,At.chunk,Bool.and_eq_true,At.ok,At.revpos,decide_eq_true_eq]
  by_cases h:i.rev.val=value p.1 ∧ p.2[i.val]=true <;>simp [h]

theorem verdict:Prints source (fun p=>[decide (∃i:Fin p.2.length,i.rev.val=value p.1 ∧ p.2[i.val]=true)]):=by
  apply (scanned.ifEmpty (constant source [false]) (constant source [true])).congr;intro p
  by_cases eq:(chunks p).length=0
  · rw [if_pos eq,decide_eq_false (fun h=>(seen p).mpr h eq)]
  · rw [if_neg eq,decide_eq_true ((seen p).mp eq)]

end Paper7.NativeValueOracle.BinaryIndex
#print axioms Paper7.NativeValueOracle.BinaryIndex.verdict
