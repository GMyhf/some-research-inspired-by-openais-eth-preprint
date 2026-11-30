import Paper7.QuadraticVerifierPhysicalOutputFormat

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open CircuitLanguages CircuitEncoding

def loadRows (W : ℕ):ℕ→List Bool→Option (List (List Bool) × List Bool)
  | 0,_=>none
  | _+1,[]=>none
  | _+1,false::rest=>some ([],rest)
  | k+1,true::rest=>do
    if W>rest.length then none else
      let t←loadRows W k (rest.drop W)
      return (rest.take W::t.1,t.2)

def parse : List Bool→Option (Tape.FinalRows × List Bool)
  | []=>none
  | false::rest=>some (none,rest)
  | true::rest=>do
    let (d,tail)←Code.readUnary rest
    let (rows,later)←loadRows (polyCells d) (tail.length+1) tail
    return (some (d,rows),later)

theorem loaded (rs : List (List Bool)) (w : ℕ) (each:∀r∈rs,r.length=w) (k : ℕ) (fit:rs.length<k) (tail : List Bool):
    loadRows w k (rs.flatMap (fun r=>true::r)++false::tail)=some (rs,tail):=by
  induction rs generalizing k with
  | nil=>cases k with
         | zero=>simp at fit
         | succ k=>rfl
  | cons r rs ih=>
    have len:=each r (List.mem_cons_self ..)
    have pr:=fun a ha=>each a (List.mem_cons_of_mem r ha)
    cases k with
    | zero=>simp at fit
    | succ k=>
      let rest:=rs.flatMap (fun r=>true::r)++false::tail
      have next:=ih pr k (by simpa using fit)
      have safe:w≤(r++rest).length:=by rw [List.length_append,len];omega
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc,loadRows]
      change (do if w>(r++rest).length then none else
                   let t←loadRows w k ((r++rest).drop w)
                   return ((r++rest).take w::t.1,t.2))=_
      rw [if_neg safe.not_gt,←len,List.drop_left,List.take_left,len]
      rw [next];rfl

theorem size_le (rs : List (List Bool)):rs.length≤(rs.flatMap (fun r=>true::r)).length:=by
  induction rs with
  | nil=>rfl
  | cons a as ih=>simp only [List.flatMap_cons,List.length_append,List.length_cons];omega

def valid (out : Tape.FinalRows):Prop:=match out with
  | none=>True
  | some (d,rows)=>∀r∈rows,r.length=polyCells d

theorem reads (out : Tape.FinalRows) (h:valid out) (tail : List Bool):parse (format out++tail)=some (out,tail):=by
  cases out with
  | none=>rfl
  | some x=>
    obtain ⟨d,rs⟩:=x
    let part:=rs.flatMap (fun r=>true::r);let rest:=part++false::tail
    have len:rs.length≤part.length:=size_le rs
    have cap:rs.length<rest.length+1:=by dsimp [rest];simp only [List.length_append,List.length_cons];omega
    have payload:format (some (d,rs))++tail=true::(Fields.unary d++rest):=by simp [format,rest,part,List.append_assoc]
    rw [payload,parse,Fields.read_unary]
    change (do let t←loadRows (polyCells d) (rest.length+1) rest;pure (some (d,t.1),t.2))=_
    rw [loaded rs (polyCells d) h _ cap tail];rfl

theorem summary_valid {qs : List (Poly n)} (res:Result qs):valid (Tape.summary res):=by
  cases res with
  | inconsistent _=>trivial
  | reduced d rs _ _ _ _ _ _ _ _=>
    change ∀r∈rs.map Tape.encode,r.length=polyCells d
    intro r hr;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hr;exact Tape.encode_length q

theorem source_parse (qs : List (Poly n)) (tail : List Bool):
    parse (format (Tape.summary (reduce n qs))++tail)=some (Tape.summary (reduce n qs),tail):=reads _ (summary_valid _) tail

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.source_parse

