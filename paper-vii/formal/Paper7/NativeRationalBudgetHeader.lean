import Paper7.NativeCounterUnaryRead
import Paper7.NativeRationalUnknownBudgetPrint

namespace Paper7.NativeRationalUnknownBudget
open CircuitLanguages CircuitLanguages.Preparation Relativized Counter ReductionLanguages
open NativeCounterUnaryRead
open UnaryFields (Part split rest used)

def first (xs:Word):Part:=split xs
def second (xs:Word):Part:=split (rest (first xs))
def third (xs:Word):Part:=split (rest (second xs))
def degree (xs:Word):ℕ:=(first xs).n
def edges (xs:Word):ℕ:=(second xs).n
def height (xs:Word):ℕ:=(third xs).n
def prefixOne (xs:Word):Word:=front (first xs)
def prefixTwo (xs:Word):Word:=prefixOne xs++front (second xs)
def prefixThree (xs:Word):Word:=prefixTwo xs++front (third xs)
def readProgram:Piece 8:=
  ((Piece.ofCode (NativeCounterUnaryRead.code 0)).thenDo (.ofCode (NativeCounterUnaryRead.code 5))).thenDo
    (.ofCode (NativeCounterUnaryRead.code 6))

theorem prefixes (xs:Word):
    prefixOne xs++rest (first xs)=xs ∧ prefixTwo xs++rest (second xs)=xs:=by
  have a:prefixOne xs++rest (first xs)=xs:=front_rest xs
  have b:front (second xs)++rest (second xs)=rest (first xs):=front_rest (rest (first xs))
  refine ⟨a,?_⟩
  change (prefixOne xs++front (second xs))++rest (second xs)=xs
  rw [List.append_assoc,b,a]

theorem read (xs:Word) (A:Word→Bool):
    Runs readProgram (Fields.word xs) A Data.empty
      ⟨(prefixThree xs).length,(bank (degree xs) (edges xs) (height xs) 0 0 ([]:Word)).reg,[]⟩
      (degree xs+edges xs+height xs+5):=by
  let zero:Fin 8→ℕ:=fun _=>0
  let r1:=labels (0:Fin 8) zero (degree xs)
  let r2:=labels (5:Fin 8) r1 (edges xs)
  let r3:=labels (6:Fin 8) r2 (height xs)
  have a:=total (0:Fin 8) [] xs [] zero A
  have b:=total (5:Fin 8) (prefixOne xs) (rest (first xs)) [] r1 A
  have c:=total (6:Fin 8) (prefixTwo xs) (rest (second xs)) [] r2 A
  have p1:(prefixOne xs).length=used (first xs):=front_length _
  have p2:(prefixTwo xs).length=(prefixOne xs).length+used (second xs):=by
    rw [prefixTwo,List.length_append,front_length]
  have p3:(prefixThree xs).length=(prefixTwo xs).length+used (third xs):=by
    rw [prefixThree,List.length_append,front_length]
  rw [(prefixes xs).1] at b
  rw [(prefixes xs).2] at c
  change Runs _ _ A (record 0 zero []) (record (0+used (first xs)) r1 []) (degree xs+1) at a
  change Runs _ _ A (record (prefixOne xs).length r1 [])
    (record ((prefixOne xs).length+used (second xs)) r2 []) (edges xs+1) at b
  change Runs _ _ A (record (prefixTwo xs).length r2 [])
    (record ((prefixTwo xs).length+used (third xs)) r3 []) (height xs+1) at c
  rw [←p1,Nat.zero_add] at a
  rw [←p2] at b
  rw [←p3] at c
  have all_:=run_join (run_join a b) c
  have regs:r3=(bank (degree xs) (edges xs) (height xs) 0 0 ([]:Word)).reg:=by
    funext i;fin_cases i <;> simp [r3,r2,r1,zero,labels,bank]
  have time:((degree xs+1)+1+(edges xs+1))+1+(height xs+1)=degree xs+edges xs+height xs+5:=by omega
  rw [regs,time] at all_
  exact all_

theorem measured_bound (xs:Word):degree xs+edges xs+height xs≤xs.length:=by
  have a:=UnaryFields.partition xs
  have b:=UnaryFields.partition (rest (first xs))
  have c:=UnaryFields.partition (rest (second xs))
  change used (first xs)+(rest (first xs)).length=xs.length at a
  change used (second xs)+(rest (second xs)).length=(rest (first xs)).length at b
  change used (third xs)+(rest (third xs)).length=(rest (second xs)).length at c
  unfold used at a b c
  unfold degree edges height
  omega

def source (δ M H:ℕ) (xs:Word):Input:=Fields.word (Fields.unary δ++Fields.unary M++Fields.unary H++xs)

theorem original_fields (δ M H:ℕ) (xs:Word):
    degree (Fields.bits (source δ M H xs))=δ ∧ edges (Fields.bits (source δ M H xs))=M ∧
      height (Fields.bits (source δ M H xs))=H:=by
  simp only [source,Fields.bits_word,List.append_assoc,degree,edges,height,first,second,third,
    split_unary,rest,Option.getD_some,eq_self,and_self]

end Paper7.NativeRationalUnknownBudget
#print axioms Paper7.NativeRationalUnknownBudget.read
#print axioms Paper7.NativeRationalUnknownBudget.original_fields
