import Paper7.NativeValueOrdinaryBatch
import Paper7.NativeDfsArchiveKeys

/-! A raw count-bit query may use any legal binary field width. Its
layout is two nested self-delimiting pairs. The original parser is
recovered in both directions, including zero-width and trailing bits. -/
noncomputable section
namespace Paper7.NativeValueOracle.RawCount
open NativeDfsControl NativeDfsControl.Files CircuitLanguages CircuitLanguages.Preparation
open CircuitLanguages.Relativized ReductionLanguages CircuitEncoding.Code

abbrev Parts:=Files.Word×Files.Word
def source (p:Parts):Files.Word:=true::Files.pair (Files.pair p.1 p.2) []
def index_ (p:Parts):ℕ:=FiniteThreshold.number p.1.get

theorem read_limb (bits rest:Files.Word):
    Fields.readNat (Files.pair bits rest)=some (FiniteThreshold.number bits.get,rest):=by
  change Fields.readNat (Fields.unary bits.length++(bits++rest))=_
  rw [Fields.readNat,Fields.read_unary];change readNumber bits.length (bits++rest)=_
  have h:=readBits_ofFn bits.length bits.get rest
  rw [List.ofFn_get] at h;rw [readNumber,h];rfl

theorem parsed (p:Parts):CountBits.decode (source p)=some (index_ p,Fields.word p.2):=by
  have eq:source p=true::header (Files.pair p.1 p.2):=by simp [source,Files.pair,Counter.Tagged.pairWord,header]
  rw [eq,CountBits.decode]
  have outer:=split_header (Files.pair p.1 p.2) [];rw [List.append_nil] at outer
  simp only [outer,bind,pure,Option.bind_some,ne_eq,not_true_eq_false,if_false,read_limb];rfl

theorem read_bits_back {B:ℕ} {s xs:Files.Word} {bits:Fin B→Bool} (h:readBits B s=some (bits,xs)):
    s=List.ofFn bits++xs:=by
  induction B generalizing s xs with
  | zero=>simp only [readBits,Option.some.injEq,Prod.mk.injEq] at h;simpa only [List.ofFn_zero,List.nil_append] using h.2
  | succ B ih=>
    cases s with
    | nil=>simp [readBits] at h
    | cons b bs=>
      cases e:readBits B bs with
      | none=>simp [readBits,e] at h
      | some p=>
        rcases p with ⟨z,t⟩;simp only [readBits,e,bind,pure,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩:=h
        rw [List.ofFn_succ];change b::bs=b::(List.ofFn z++t);rw [ih e]

theorem unary_back {s rest:Files.Word} {n:ℕ} (h:readUnary s=some (n,rest)):
    s=Fields.unary n++rest:=by
  induction s generalizing n rest with
  | nil=>simp [readUnary] at h
  | cons a xs ih=>
    cases a with
    | false=>simp only [readUnary,Option.some.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h;rfl
    | true=>
      cases e:readUnary xs with
      | none=>simp [readUnary,e] at h
      | some p=>
        rcases p with ⟨j,s⟩;simp only [readUnary,e,bind,pure,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩:=h
        rw [ih e];simp only [Fields.unary,List.replicate_succ,List.cons_append]

theorem successful {raw:Files.Word} {j:ℕ} {x:Input} (h:CountBits.decode raw=some (j,x)):
    ∃p:Parts,raw=source p ∧ index_ p=j ∧ Fields.word p.2=x:=by
  cases raw with
  | nil=>simp [CountBits.decode] at h
  | cons b s=>
    cases b with
    | false=>simp [CountBits.decode] at h
    | true=>
      cases first_:readUnary s with
      | none=>simp [CountBits.decode,splitHeader,first_] at h
      | some rec_=>
        rcases rec_ with ⟨n,data⟩
        by_cases fits:n≤data.length
        · by_cases rest:data.drop n=[]
          · have eq_:data.take n=data:=by rw [←List.take_append_drop n data] at rest ⊢;simp_all
            have length_:data.length=n:=by have z:=congrArg List.length rest;simp only [List.length_drop,List.length_nil] at z;omega
            have valid:Fields.readNat data=some (j,Fields.bits x):=by
              cases m:Fields.readNat data with
              | none=>simp [CountBits.decode,splitHeader,first_,fits,rest,eq_,m] at h
              | some a=>
                rcases a with ⟨k,tail_⟩;simp [CountBits.decode,splitHeader,first_,fits,rest,eq_,m] at h
                obtain ⟨rfl,rfl⟩:=h;rw [Fields.bits_word]
            cases v:readUnary data with
            | none=>simp [Fields.readNat,v] at valid
            | some t=>
              rcases t with ⟨d,u⟩
              cases w:readBits d u with
              | none=>simp [Fields.readNat,readNumber,v,w] at valid
              | some z=>
                rcases z with ⟨bits,tail_⟩
                simp only [Fields.readNat,v,readNumber,w,bind,pure,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at valid
                let p:Parts:=(List.ofFn bits,tail_)
                have inner:data=Files.pair p.1 p.2:=by
                  rw [unary_back v,read_bits_back w];change Fields.unary d++_=Fields.unary (List.ofFn bits).length++_;rw [List.length_ofFn]
                refine ⟨p,?_,?_,?_⟩
                · rw [unary_back first_,←length_,inner];simp [source,Files.pair,Counter.Tagged.pairWord]
                · change FiniteThreshold.number (Fields.word (Fields.bits (⟨d,bits⟩:Input))).2=j
                  rw [Fields.word_bits];exact valid.1
                · change Fields.word tail_=x;rw [valid.2,Fields.word_bits]
          · simp [CountBits.decode,splitHeader,first_,fits,rest] at h
        · simp [CountBits.decode,splitHeader,first_,fits] at h

end Paper7.NativeValueOracle.RawCount
#print axioms Paper7.NativeValueOracle.RawCount.successful
