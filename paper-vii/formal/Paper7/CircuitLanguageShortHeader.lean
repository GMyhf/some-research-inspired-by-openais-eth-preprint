import Paper7.CircuitLanguageUnaryBoundaries

/-! Decode the standard outer input/witness header and the two original
unary fields of the compressed unary-language query. All candidate
short words, including malformed words, reach a specified state. -/
namespace Paper7.CircuitLanguages.Preparation.ShortHeader
open Relativized Counter UnaryFields

def token (p : Part) := List.replicate p.n true++if p.tail.isSome then [false] else []

theorem agrees (w : Word) : token (split w)++rest (split w)=w := by
  have e := original w
  cases h : (split w).tail <;> simpa [token,rest,row,h,List.append_assoc] using e

theorem token_size (p : Part) : (token p).length=used p := by cases h : p.tail <;> simp [token,h,used]

def missingCount (p : Part) := (!p.tail.isSome).toNat
def shape (d left B err : ℕ) (i : Fin 10) := if i=0 then d else if i=1 then left else if i=2 then B else if i=3 then err else 0

theorem pad_regs (w : Word) : after .padding (shape 0 w.length 0 0) (split w)=
    shape (split w).n (rest (split w)).length 0 (missingCount (split w)) := by
  let p := split w
  have size : used p+(rest p).length=w.length := partition w
  change after _ _ p=shape p.n (rest p).length 0 (missingCount p)
  funext i
  cases h : p.tail <;> fin_cases i <;> simp +decide [after,labels,shape,left,limited,dst,missingCount,h] <;> omega

theorem width_regs (w : Word) (d err : ℕ) : after .digitWidth (shape d w.length 0 err) (split w)=
    shape d (rest (split w)).length (split w).n (err+missingCount (split w)) := by
  let p := split w
  have size : used p+(rest p).length=w.length := partition w
  change after _ _ p=shape d (rest p).length p.n (err+missingCount p)
  funext i
  cases h : p.tail <;> fin_cases i <;> simp +decide [after,labels,shape,left,limited,dst,missingCount,h] <;> omega

def padPart (q : Word) := split q
def widthPart (q : Word) := split (rest (padPart q))
def payload (q : Word) := rest (widthPart q)
def beginning (q : Word) := (Fields.unary q.length++token (padPart q))++token (widthPart q)

def program : Piece 10 := ((Piece.ofCode (UnaryFields.code .pairLength)).thenDo
  (.ofCode (UnaryFields.code .padding))).thenDo (.ofCode (UnaryFields.code .digitWidth))

def result (q : Word) := record (beginning q).length
  (shape (padPart q).n (payload q).length (widthPart q).n (missingCount (padPart q)+missingCount (widthPart q))) []

theorem raw_input (q y : Word) : beginning q++(payload q++y)=Tagged.pairWord q y := by
  unfold beginning payload widthPart padPart Tagged.pairWord
  rw [List.append_assoc,List.append_assoc,←List.append_assoc (token (split (rest (split q)))) _ y,agrees,
    ←List.append_assoc (token (split q)) _ y,agrees]

theorem read (q y : Word) (A : Word→Bool) :
    Runs program (Fields.word (Tagged.pairWord q y)) A Data.empty (result q)
      (q.length+(padPart q).n+(widthPart q).n+5) := by
  let x := Fields.word (Tagged.pairWord q y)
  let l := Fields.unary q.length
  let p := padPart q
  let b := widthPart q
  let base := record l.length (shape 0 q.length 0 0) []
  let mid := record (l++token p).length (shape p.n (rest p).length 0 (missingCount p)) []
  have len : l.length=q.length+1 := by simp [l,Fields.unary]
  have initialRegs : labels .pairLength (fun _=>0) q.length (q.length+1)=shape 0 q.length 0 0 := by
    funext i;fin_cases i <;> simp +decide [labels,shape]
  have first : Runs (.ofCode (UnaryFields.code .pairLength)) x A Data.empty base (q.length+1) := by
    refine ⟨(1:Fin 3),?_⟩
    have h := parsed .pairLength [] (q++y) [] (fun _=>0) q.length A (by simp)
    simpa [x,Tagged.pairWord,base,len,initialRegs,record,Data.empty] using h
  have second : Runs (.ofCode (UnaryFields.code .padding)) x A base mid (p.n+1) := by
    have h := bounded .padding (by decide) l q y [] (shape 0 q.length 0 0) rfl A
    simpa only [base,mid,x,Tagged.pairWord,l,p,padPart,List.length_append,token_size,pad_regs] using h
  have src : (l++token p)++(rest p++y)=Tagged.pairWord q y := by
    simp only [List.append_assoc,←List.append_assoc (token p) (rest p) y,show token p++rest p=q from agrees q,Tagged.pairWord,l]
  have third : Runs (.ofCode (UnaryFields.code .digitWidth)) x A mid (result q) (b.n+1) := by
    have h := bounded .digitWidth (by decide) (l++token p) (rest p) y [] (shape p.n (rest p).length 0 (missingCount p)) rfl A
    dsimp only at h
    rw [src,width_regs] at h
    simpa only [mid,result,beginning,List.length_append,token_size,x,l,p,b,padPart,widthPart,payload] using h
  exact run_more (run_join (run_join first second) third) (by dsimp only [p,b];omega)

end Paper7.CircuitLanguages.Preparation.ShortHeader
#print axioms Paper7.CircuitLanguages.Preparation.ShortHeader.read
