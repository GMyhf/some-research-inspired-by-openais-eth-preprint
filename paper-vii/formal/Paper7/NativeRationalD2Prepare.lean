import Paper7.NativeRationalD2Height
import Paper7.NativeDfsFileCallSpace

/-! No-height preparation on the original source: scan the graph's
actual maximum degree, sum its declared heights, run the paid exponential
unary-height constructor, and retain the unchanged local source archive. -/
noncomputable section
namespace Paper7.NativeRationalD2
open NativeDfsActive.Storage NativeDfsControl NativeDfsControl.Files
open CircuitBlocks.Boundary.Monomial CircuitBlocks.Boundary.Monomial.SourceGraph
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem base_degree:Prints Given.base (fun x=>tally (degree x.g)):=by
  let env:=fun x:Given=>NativeGraphMeasure.values x.g.E x.g.V x.g.H 0
  have vals (i:Fin 4):Prints Given.base (fun x=>tally (env x i)):=by
    fin_cases i
    · exact base_param 0
    · exact base_param 1
    · exact base_param 2
    · exact constant _ []
  have graph:Prints Given.base (fun x=>x.g.raw):=(copy Given.base).second.second.first
  exact (frame Given.base (by decide:4≤252) env _ vals graph).then_ (degree_file.reindex Given.g)

def Given.heightInput (x:Given):Files.Word:=Fields.bits (NativeRationalUnknownBudget.source (degree x.g) x.g.E x.H [])
def Given.heightReply (x:Given):Files.Word:=Fields.unary x.automatic
def Given.resumed (x:Given):Files.Word:=pair x.heightReply x.base
def Given.expScale (x:Given):=2^(degree x.g)*(x.coreSize+1)

theorem header:Prints Given.base Given.heightInput:=by
  have delim:=constant Given.base [false]
  have d:Prints Given.base (fun x=>Fields.unary (degree x.g)):=base_degree.append delim
  have M:Prints Given.base (fun x=>Fields.unary x.g.E):=(base_param 0).append delim
  have H:Prints Given.base (fun x=>Fields.unary x.H):=base_heights.append delim
  apply ((d.append M).append H).congr;intro x
  simp [Given.heightInput,NativeRationalUnknownBudget.source,Fields.bits_word]

theorem automatic_source:Prints Given.resumed (fun x=>(x.withB x.automatic).source):=by
  have n:Prints Given.resumed (fun x=>tally x.automatic):=by
    apply ((copy Given.resumed).first.then_ (substitute Given.heightReply (fun b=>if b then [true] else []))).congr
    intro x
    change (List.replicate x.automatic true++[false]).flatMap _=List.replicate x.automatic true
    simp only [List.flatMap_append,List.flatMap_singleton,Bool.false_eq_true,ite_false,List.append_nil]
    induction x.automatic with
    | zero=>rfl
    | succ k ih=>rw [List.replicate_succ,List.flatMap_cons,ih];rfl
  exact n.both (copy Given.resumed).second

theorem scaled_bounds (x:Given):x.coreSize≤x.expScale ∧ x.automatic≤12*x.expScale ∧
    96*2^(degree x.g)*((NativeRationalUnknownBudget.source (degree x.g) x.g.E x.H []).1+1)≤768*x.expScale:=by
  let N:=x.coreSize;let δ:=degree x.g
  have E:x.g.E+x.H≤N:=by unfold N Given.coreSize;omega
  have degree_le:δ≤N+1:=(room x.g).2.trans (by omega)
  have P:0<(2:ℕ)^δ:=Nat.two_pow_pos _
  have base:N≤2^δ*(N+1):=by nlinarith [Nat.mul_le_mul_right (N+1) P]
  have d:δ+x.g.E+x.H+1≤3*(N+1):=by omega
  have h:=Nat.mul_le_mul_left (2^δ) d
  have budget:=NativeRationalUnknownBudget.value_bound δ x.g.E x.H
  have input:(NativeRationalUnknownBudget.source δ x.g.E x.H []).1=δ+x.g.E+x.H+3:=by
    simp only [NativeRationalUnknownBudget.source,Fields.word,Fields.unary,List.length_append,
      List.length_replicate,List.length_cons,List.length_nil];omega
  have clock:=Nat.mul_le_mul_left (2^δ) (show δ+x.g.E+x.H+3+1≤8*(N+1) by omega)
  change N≤2^δ*(N+1) ∧ NativeRational.unknownHeight x.g.E δ x.H≤12*(2^δ*(N+1)) ∧ 96*2^δ*((NativeRationalUnknownBudget.source δ x.g.E x.H []).1+1)≤768*(2^δ*(N+1))
  rw [input];exact ⟨base,by nlinarith [h,budget],by nlinarith [clock]⟩

theorem automatic_preparation:
    ∃D:Decider,∃o:Fin D.k,∃A e:ℕ,∀x:Given,let P:=A*(x.expScale+1)^e
      ∃t≤P,FileCall.Returns D o (Fields.word x.base) (Fields.word (x.withB x.automatic).source) t P:=by
  obtain ⟨D,o,K,k,run⟩:=callback header automatic_source NativeRationalUnknownBudget.device NativeRationalUnknownBudget.output
  obtain ⟨B,b,len⟩:=base_size
  have poly:PolyBound (fun n=>K*(B*(n+1)^b+(12*n+1)+1)^k+768*n):=by
    repeat' first|exact PolyBound.identity|apply PolyBound.constant|apply PolyBound.add|apply PolyBound.mul|apply PolyBound.pow
  obtain ⟨A,e,pay⟩:=poly;refine ⟨D,o,A,e,?_⟩;intro x
  have lim:=scaled_bounds x
  obtain ⟨u,hu,stop,head,bytes⟩:=NativeRationalUnknownBudget.original_file (degree x.g) x.g.E x.H []
  have good:FileCall.Returns NativeRationalUnknownBudget.device NativeRationalUnknownBudget.output (Fields.word x.heightInput)
      (Fields.word x.heightReply) u u:=by
    unfold Given.heightInput Given.heightReply Given.automatic;rw [Fields.word_bits]
    exact FileCall.from_clock _ _ _ _ _ ⟨stop,head,bytes⟩
  obtain ⟨t,time,done⟩:=run x u u good
  have original:x.base.length≤B*(x.expScale+1)^b:=(len x).trans
    (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right lim.1 1) _))
  have reply:x.heightReply.length≤12*x.expScale+1:=by
    simpa only [Given.heightReply,Fields.unary,List.length_append,List.length_replicate,List.length_singleton] using
      Nat.add_le_add_right lim.2.1 1
  have sum:=Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add original reply) 1) k)
  have costs:K*(x.base.length+x.heightReply.length+1)^k+u≤A*(x.expScale+1)^e:=
    (Nat.add_le_add sum (hu.trans lim.2.2)).trans (pay _)
  exact ⟨t,time.trans costs,space_mono done costs⟩

end Paper7.NativeRationalD2
#print axioms Paper7.NativeRationalD2.automatic_preparation
