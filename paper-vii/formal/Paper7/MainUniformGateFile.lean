import Paper7.MainUniformHermiteFile

/-! A shared scalar DAG file with explicit disjoint tags for its primary
inputs, preceding gates and signed rational literals. Each pointer has
the published binary width; every denominator is an ordinary word. -/
noncomputable section
namespace Paper7.MainUniform.Dag
open NativeDfsControl NativeDfsControl.Files NativeBinary CircuitLanguages CircuitLanguages.Preparation

inductive Atom where
  | input (index:ℕ)
  | gate (index:ℕ)
  | literal (num den:Files.Word)
  deriving DecidableEq

structure Row where
  mul : Bool
  a : Atom
  b : Atom
  deriving DecidableEq

def Atom.bytes (B:ℕ):Atom→Files.Word
  | .input i=>false::false::CircuitEncoding.Code.field B i
  | .gate i=>false::true::CircuitEncoding.Code.field B i
  | .literal n d=>true::(n++d)

def Atom.fits (B W:ℕ):Atom→Prop
  | .input i | .gate i=>i<2^B
  | .literal n d=>n.length=W ∧ d.length=W

def Atom.parse (B W:ℕ):Files.Word→Option (Atom×Files.Word)
  | true::xs=>if 2*W≤xs.length then some (.literal (xs.take W) ((xs.drop W).take W),xs.drop (W+W)) else none
  | false::kind::xs=>if B≤xs.length then
      let i:=NativeJetBinaryPower.exponent (xs.take B)
      some (if kind then .gate i else .input i,xs.drop B)
    else none
  | _=>none

private theorem pointer (B i:ℕ) (tail:Files.Word) (h:i<2^B):
    NativeJetBinaryPower.exponent ((CircuitEncoding.Code.field B i++tail).take B)=i ∧
    (CircuitEncoding.Code.field B i++tail).drop B=tail:=by
  let word:=CircuitEncoding.Code.field B i
  have len_:word.length=B:=CircuitEncoding.Code.field_length ..
  have t:(word++tail).take B=word:=by rw [←len_,List.take_left]
  have d:(word++tail).drop B=tail:=by rw [←len_,List.drop_left]
  refine ⟨?_,d⟩;rw [t]
  rw [show word=(BitStream.low B i []).reverse from PermissionExposedParameterField.field_reverse B i h]
  exact NativeJetBinaryPower.padded_exact B i h

theorem Atom.parsed (a:Atom) (B W:ℕ) (tail:Files.Word) (fit:a.fits B W):
    parse B W (a.bytes B++tail)=some (a,tail):=by
  cases a with
  | input i | gate i=>
    have enough:B≤(CircuitEncoding.Code.field B i++tail).length:=by simp [CircuitEncoding.Code.field_length]
    obtain ⟨val_,d⟩:=pointer B i tail fit
    simp only [bytes,List.cons_append,parse,if_pos enough,val_,d,Bool.false_eq_true,if_false,if_true]
  | literal n d=>
    obtain ⟨hn,hd⟩:=fit
    have data:=List.append_assoc n d tail
    have a:((n++d)++tail).take W=n:=by rw [data,←hn,List.take_left]
    have b:((n++d)++tail).drop W=d++tail:=by rw [data,←hn,List.drop_left]
    have c:(d++tail).take W=d:=by rw [←hd,List.take_left]
    have all_:((n++d)++tail).drop (W+W)=tail:=by rw [←List.drop_drop,b,←hd,List.drop_left]
    have room:2*W≤((n++d)++tail).length:=by simp only [List.length_append,hn,hd];omega
    simp only [bytes,List.cons_append,parse,if_pos room,a,b,c,all_]

def Row.bytes (B:ℕ) (r:Row):Files.Word:=r.mul::(r.a.bytes B++r.b.bytes B)
def Row.parse (B W:ℕ):Files.Word→Option (Row×Files.Word)
  | []=>none
  | b::xs=>do
    let (left,rest)←Atom.parse B W xs
    let (right,tail)←Atom.parse B W rest
    return (⟨b,left,right⟩,tail)

theorem Row.parsed (r:Row) (B W:ℕ) (tail:Files.Word) (h:r.a.fits B W ∧ r.b.fits B W):
    parse B W (r.bytes B++tail)=some (r,tail):=by
  simp only [bytes,List.cons_append,List.append_assoc,parse,Atom.parsed _ _ _ _ h.1,Option.bind_eq_bind,Option.bind_some,
    Atom.parsed _ _ _ _ h.2];rfl

def readRows (B W:ℕ):ℕ→Files.Word→Option (List Row×Files.Word)
  | 0,xs=>some ([],xs)
  | n+1,xs=>do
    let (r,more)←Row.parse B W xs
    let (rows,tail)←readRows B W n more
    return (r::rows,tail)

theorem parsed (rs:List Row) (B W:ℕ) (tail:Files.Word)
    (ok:∀r∈rs,r.a.fits B W ∧ r.b.fits B W):
    readRows B W rs.length ((rs.flatMap (Row.bytes B))++tail)=some (rs,tail):=by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    have yes:=ok r List.mem_cons_self
    have rest:=ih (fun x hx=>ok x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons,List.flatMap_cons,List.append_assoc,readRows,Row.parsed _ _ _ _ yes,
      Option.bind_eq_bind,Option.bind_some,rest];rfl

def signed (w:ℕ) (b:Files.Word):ℤ:=NativeHermiteMachine.Coefficients.readSigned w b
def Atom.value {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x bank:ℕ→A):Atom→A
  | .input j=>x j
  | .gate j=>bank j
  | .literal n d=>algebraMap ℚ A ((signed W n:ℚ)/(signed W d:ℚ))

def Row.value {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x bank:ℕ→A) (r:Row):A:=
  if r.mul then r.a.value W x bank*r.b.value W x bank else r.a.value W x bank+r.b.value W x bank

def Atom.legal (W m j:ℕ):Atom→Prop
  | .input i=>i<m
  | .gate i=>i<j
  | .literal _ d=>signed W d≠0

def run {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x:ℕ→A):ℕ→List Row→(ℕ→A)→(ℕ→A)
  | _,[],bank=>bank
  | j,r::rows,bank=>run W x (j+1) rows (Function.update bank j (r.value W x bank))

theorem run_append {A:Type} [CommRing A] [Algebra ℚ A] (W:ℕ) (x bank:ℕ→A) (j:ℕ) (r s:List Row):
    run W x j (r++s) bank=run W x (j+r.length) s (run W x j r bank):=by
  induction r generalizing bank j with
  | nil=>rfl
  | cons a r ih=>
    rw [List.cons_append,run,ih,run,List.length_cons]
    congr 1;omega

end Paper7.MainUniform.Dag
#print axioms Paper7.MainUniform.Dag.parsed
#print axioms Paper7.MainUniform.Dag.run_append
