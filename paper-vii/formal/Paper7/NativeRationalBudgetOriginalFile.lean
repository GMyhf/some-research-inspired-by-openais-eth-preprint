import Paper7.NativeRationalBudgetHeader
import Paper7.CircuitLanguageDecoderTape

namespace Paper7.NativeRationalUnknownBudget
open CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
open WordSimulation WordSimulation.MultiTape CounterCode CounterCode.Stmt

abbrev value (xs:Word):ℕ:=NativeRational.unknownHeight (edges xs) (degree xs) (height xs)
def emitProgram:Stmt Bool 8:=.seq (print true) (.emit false)
def wholeProgram:Piece 8:=readProgram.thenDo (.arith emitProgram)
def device:Decider:=warm wholeProgram
def output:Fin device.k:=Counter.port 8
def result (x:Input):Input:=Fields.word (Fields.unary (value (Fields.bits x)))
def rawTime (xs:Word):ℕ:=degree xs+edges xs+height xs+printFee (degree xs) (edges xs) (height xs)+7

theorem raw (x:Input) (A:Word→Bool):
    ∃s:Data 8,Runs wholeProgram x A Data.empty s (rawTime (Fields.bits x)) ∧
      s.word=Fields.unary (value (Fields.bits x)):=by
  let xs:=Fields.bits x
  let δ:=degree xs
  let M:=edges xs
  let H:=height xs
  have first:=read xs A
  rw [Fields.word_bits] at first
  obtain ⟨t,bill,computed⟩:=printed δ M H ([]:Word) true
  let final_:=bank δ M H (2^δ) 0 (List.replicate (NativeRational.unknownHeight M δ H) true)
  have emit_:Does (.emit false) final_ 1 {final_ with out:=final_.out++[false]}:=Does.emit ..
  have last:Does emitProgram (bank δ M H 0 0 ([]:Word)) (t+1) {final_ with out:=Fields.unary (NativeRational.unknownHeight M δ H)}:=
    Does.seq computed emit_
  have joined:=run_join first (run_more (run_arith x A ((prefixThree xs).length:ℤ) last) (Nat.add_le_add_right bill 1))
  refine ⟨⟨(prefixThree xs).length,final_.reg,Fields.unary (NativeRational.unknownHeight M δ H)⟩,?_,rfl⟩
  convert joined using 1
  dsimp only [rawTime,xs,δ,M,H]
  omega

theorem value_bound (δ M H:ℕ):NativeRational.unknownHeight M δ H≤4*2^δ*(δ+M+H+1):=by
  have p:1≤2^δ:=Nat.one_le_pow δ 2 (by decide)
  unfold NativeRational.unknownHeight
  nlinarith [Nat.mul_le_mul_right δ p,Nat.mul_le_mul_right M p,Nat.mul_le_mul_right H p]

theorem raw_bound (xs:Word):rawTime xs≤72*2^degree xs*(xs.length+1):=by
  have measured:=measured_bound xs
  have counted:=print_charged (degree xs) (edges xs) (height xs)
  have p:1≤2^degree xs:=Nat.one_le_pow _ 2 (by decide)
  have combined:64*2^degree xs*(degree xs+edges xs+height xs+1)≤64*2^degree xs*(xs.length+1):=
    Nat.mul_le_mul_left _ (by omega)
  unfold rawTime
  nlinarith [Nat.mul_le_mul_right (xs.length+1) p]

theorem returned (x:Input):
    Decoder.At device output x (result x) (96*2^degree (Fields.bits x)*(x.1+1)):=by
  obtain ⟨s,path,data⟩:=raw x (fun _=>false)
  obtain ⟨t,price,stop,head,printed⟩:=warmed path
  have bound:=raw_bound (Fields.bits x)
  have len:(Fields.bits x).length=x.1:=List.length_ofFn
  have value_:value (Fields.bits x)≤4*2^degree (Fields.bits x)*(x.1+1):=
    (value_bound _ _ _).trans (Nat.mul_le_mul_left _ (by have:=measured_bound (Fields.bits x);rw [len] at this;omega))
  have outlen:s.word.length=value (Fields.bits x)+1:=by rw [data];simp only [Fields.unary,List.length_append,List.length_replicate,List.length_singleton]
  have p:1≤2^degree (Fields.bits x):=Nat.one_le_pow _ 2 (by decide)
  rw [len] at bound
  refine ⟨t,?_,stop,head,?_⟩
  · change t≤rawTime (Fields.bits x)+s.word.length+4 at price
    nlinarith [Nat.mul_le_mul_right (x.1+1) p]
  · simpa only [data,result] using printed

theorem original_file (δ M H:ℕ) (xs:Word):
    Decoder.At device output (source δ M H xs) (Fields.word (Fields.unary (NativeRational.unknownHeight M δ H)))
      (96*2^δ*((source δ M H xs).1+1)):=by
  have run_:=returned (source δ M H xs)
  simp only [result,value,(original_fields δ M H xs).1,(original_fields δ M H xs).2.1,
    (original_fields δ M H xs).2.2] at run_
  exact run_

theorem original_space (δ M H:ℕ) (xs:Word):
    ∃t,t≤96*2^δ*((source δ M H xs).1+1) ∧
      let end_:=MultiTape.run device.machine (device.initial (source δ M H xs)) t
      device.stopped end_ ∧ end_.head output=0 ∧
      (∀z b,end_.tape output z b=RawWriter.sourceCell (Fields.word (Fields.unary (NativeRational.unknownHeight M δ H))) z b) ∧
      ∀u≤t,∀i:Fin device.k,
        -(96*2^δ*((source δ M H xs).1+1):ℤ)≤(MultiTape.run device.machine (device.initial (source δ M H xs)) u).head i ∧
        (MultiTape.run device.machine (device.initial (source δ M H xs)) u).head i≤96*2^δ*((source δ M H xs).1+1):=by
  obtain ⟨t,bound,stop,head,data⟩:=original_file δ M H xs
  refine ⟨t,bound,stop,head,data,?_⟩
  intro u hu i
  have visited:=reach device.machine (device.initial (source δ M H xs)) u i
  have zero:(device.initial (source δ M H xs)).head i=0:=rfl
  rw [zero] at visited
  have le:(u:ℤ)≤96*2^δ*((source δ M H xs).1+1):=by exact_mod_cast hu.trans bound
  constructor <;> omega

end Paper7.NativeRationalUnknownBudget
#print axioms Paper7.NativeRationalUnknownBudget.original_file
#print axioms Paper7.NativeRationalUnknownBudget.original_space
