import Paper7.CircuitLanguageExplicitGrammar
import Paper7.CircuitLanguageExplicitCounts

/-! Every pair which the physical verifier accepts decodes as a complete
source circuit. The checked input bits are the actual first witness bits
and every surplus bit is zero. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding ReductionLanguages NativeBinary ResidueSegments

theorem sound (mode : Bool) (q : List Bool) (y : Fin W→Bool)
    (yes : Accepts (checker mode) (pair (Fields.word q) y)) :
    ∃(w : ℕ) (file : List Bool) (C : Circuit (Fin w)) (h : w≤W),
      q=Fields.unary w++file ∧ Code.read file=some ⟨w,C⟩ ∧ (mode=true→w=W) ∧
      (∀j : Fin W,w≤j.val→y j=false) ∧ C.eval (fun j=>y (Fin.castLE h j))=true:=by
  let xs:=List.ofFn y
  let m:=tape q xs
  let N:=(bytes q xs).length
  obtain ⟨s,fit,valid,nw,ng,bit⟩:=(raw_pair mode q y).mp yes
  let l:=layout s
  obtain ⟨query,pos⟩:=header_query q xs s N valid
  have len:N=l.assignment+W:=by
    change (bytes q xs).length=_
    rw [show l.assignment=2*q.length+1 from pos]
    simp only [bytes,List.length_append,unary_length,xs,List.length_ofFn];omega
  have size_ : s.w≤W ∧ (mode=true→s.w=W):=by
    cases mode with
    | false=>change l.assignment+s.w≤N at fit;exact ⟨by omega,fun impossible=>by contradiction⟩
    | true=>change l.assignment+s.w=N at fit;exact ⟨by omega,fun _=>by omega⟩
  obtain ⟨p,o,program,output,ev⟩:=(answer_iff s m).mp bit
  have parsed_:=read_core m s valid.2.2.1 nw ng
  have result:parsed m s=some ⟨s.w,⟨s.g,p,o⟩⟩:=by
    simp only [parsed,program,Option.bind_eq_bind,Option.bind_some,output,pure]
  have data_ : ∀j : Fin W,m (l.assignment+j.val:ℕ)=y j:=by
    apply view_field
    have field_:= (outer q xs).2.2
    rw [←pos] at field_
    simpa only [xs,List.length_ofFn] using field_
  refine ⟨s.w,core m s,⟨s.g,p,o⟩,size_.1,query,parsed_.trans result,size_.2,?_,?_⟩
  · intro j hj
    have inside : j.val-s.w<N-(l.assignment+s.w):=by have:=j.isLt;omega
    have zero_:=valid.2.2.2 (j.val-s.w) inside
    change m (l.assignment+s.w+(j.val-s.w):ℕ)=false at zero_
    rw [show l.assignment+s.w+(j.val-s.w)=l.assignment+j.val by omega,data_ j] at zero_
    exact zero_
  · have eq : ResidueSlices.rawBits m l.assignment s.w=(fun j=>y (Fin.castLE size_.1 j)):=by
      funext j;exact data_ (Fin.castLE size_.1 j)
    exact eq ▸ ev

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.sound

