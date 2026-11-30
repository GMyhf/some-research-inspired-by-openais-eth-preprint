import Paper7.CircuitLanguageResidueCertificate

/-! Invert the original four-field parser on arbitrary finite inputs.
Binary fields may be empty or contain any leading zeros. The converse
accounts for every consumed bit and forces the exact end of the file. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueGrammar
open CircuitEncoding.Code FiniteThreshold Fields

theorem unary_iff (s : List Bool) (n : ℕ) (t : List Bool) :
    readUnary s=some (n,t) ↔ s=unary n++t:=by
  constructor
  · intro eq
    induction s generalizing n t with
    | nil=>contradiction
    | cons a s ih=>
      cases a with
      | false=>simp only [readUnary,Option.some.injEq,Prod.mk.injEq] at eq;rcases eq with ⟨rfl,rfl⟩;rfl
      | true=>
        rw [readUnary] at eq
        cases h:readUnary s with
        | none=>simp [h] at eq
        | some v=>
          obtain ⟨u,l⟩:=v
          simp [h] at eq
          obtain ⟨rfl,rfl⟩:=eq
          rw [ih u l h]
          simp [unary,List.replicate_succ,List.append_assoc]
  · rintro rfl;exact read_unary n t

theorem bits_iff (n : ℕ) (s : List Bool) (x : Fin n→Bool) (t : List Bool) :
    readBits n s=some (x,t) ↔ s=List.ofFn x++t:=by
  constructor
  · intro eq
    induction n generalizing s t with
    | zero=>simpa [readBits] using congrArg (Option.map Prod.snd) eq
    | succ n ih=>
      cases s with
      | nil=>contradiction
      | cons a s=>
        rw [readBits] at eq
        cases h:readBits n s with
        | none=>simp [h] at eq
        | some u=>
          obtain ⟨f,l⟩:=u
          simp [h] at eq
          obtain ⟨rfl,rfl⟩:=eq
          rw [ih s f l h,List.ofFn_succ]
          simp
  · rintro rfl;exact readBits_ofFn .. 

def value (u : List Bool):=number u.get
def sized (u : List Bool):=unary u.length++u

theorem field_iff (s : List Bool) (n : ℕ) (t : List Bool) :
    readNat s=some (n,t) ↔ ∃u,s=sized u++t ∧ n=value u:=by
  constructor
  · intro eq
    unfold readNat at eq
    cases h:readUnary s with
    | none=>simp [h] at eq
    | some a=>
      obtain ⟨w,l⟩:=a
      simp only [h] at eq
      unfold readNumber at eq
      cases e:readBits w l with
      | none=>simp [e] at eq
      | some v=>
        obtain ⟨x,l'⟩:=v
        simp [e] at eq;obtain ⟨rfl,rfl⟩:=eq
        refine ⟨List.ofFn x,?_,?_⟩
        · rw [(unary_iff ..).mp h,(bits_iff ..).mp e];simp [sized,List.append_assoc]
        · exact (congrArg (fun w : ReductionLanguages.Input=>number w.2) (word_bits ⟨w,x⟩)).symm
  · rintro ⟨u,rfl,rfl⟩
    have e : readBits u.length (u++t)=some (u.get,t):=by simpa using readBits_ofFn u.length u.get t
    simp [sized,List.append_assoc,readNat,read_unary,readNumber,e,value]

def form (d : ℕ) (a b c : List Bool):=unary d++(sized a++(sized b++sized c))
theorem parsed (s : List Bool) (q : Sparse.Question) : Sparse.Question.read s=some q ↔
    ∃a b c,s=form q.d a b c ∧ q.n=value a ∧ q.p=value b ∧ q.r=value c:=by
  constructor
  · intro eq
    unfold Sparse.Question.read at eq
    cases h:readUnary s with
    | none=>simp [h] at eq
    | some u=>
      obtain ⟨d,t⟩:=u;cases e:readNat t with
      | none=>simp [h,e] at eq
      | some v=>
        obtain ⟨n,t'⟩:=v;cases e':readNat t' with
        | none=>simp [h,e,e'] at eq
        | some z=>
          obtain ⟨p,t''⟩:=z;cases e'':readNat t'' with
          | none=>simp [h,e,e',e''] at eq
          | some z=>
            obtain ⟨r,tail⟩:=z;cases tail with
            | cons u us=>simp [h,e,e',e''] at eq
            | nil=>
              simp [h,e,e',e''] at eq;subst q
              obtain ⟨a,ha,na⟩:=(field_iff ..).mp e
              obtain ⟨b,hb,pb⟩:=(field_iff ..).mp e'
              obtain ⟨c,hc,rc⟩:=(field_iff ..).mp e''
              exact ⟨a,b,c,by simp [(unary_iff ..).mp h,ha,hb,hc,form],na,pb,rc⟩
  · rintro ⟨a,b,c,rfl,n,p,r⟩
    have A:= (field_iff (sized a++(sized b++sized c)) q.n (sized b++sized c)).mpr ⟨a,rfl,n⟩
    have B:= (field_iff (sized b++sized c) q.p (sized c)).mpr ⟨b,rfl,p⟩
    have C:= (field_iff (sized c) q.r []).mpr ⟨c,by simp,r⟩
    simp [Sparse.Question.read,form,read_unary,A,B,C]

end Paper7.CircuitLanguages.Preparation.ResidueGrammar
#print axioms Paper7.CircuitLanguages.Preparation.ResidueGrammar.parsed

