import Paper7.FinitePrecisionIndexedCNF
import Paper7.NativeBinaryWords
import Paper7.CircuitEncodingCNF
import Paper7.CircuitLanguageFields

namespace Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
open DefinitionalCNF CircuitEncoding BitStream

abbrev Name:=ℕ⊕ℕ
def numeral (b q : ℕ):=BitStream.low b q []
def head (n : ℕ):=let k:=addressWidth (n+1);Fields.unary k++numeral k n
def varCode (w g : ℕ):Name→List Bool
  | .inl x=>false::numeral (addressWidth w) x
  | .inr j=>true::numeral (addressWidth g) j
def literalCode (w g : ℕ) (p : Name×Bool):=[true]++varCode w g p.1++[p.2]
def clauseCode (w g : ℕ) (a : Clause Name):=[true]++a.flatMap (literalCode w g)++[false]
def file (w g : ℕ) (F : CNF Name):=head w++(head g++(F.flatMap (clauseCode w g)++[false]))
def indexName:Wire (Fin w) g→Name:=Sum.map Fin.val Fin.val

theorem low_prefix (w a : ℕ) (tail : List Bool):low w a tail=numeral w a++tail:=by
  induction w generalizing a with | zero=>rfl | succ w ih=>rw [low];change _::low w (a/2) tail= _::(_++tail);rw [ih];rfl
theorem unary_prefix (w : ℕ) (tail : List Bool):BitStream.unary w tail=Fields.unary w++tail:=by
  induction w with | zero=>rfl | succ w ih=>change true::_=true::_;exact congrArg (true::·) ih
theorem heading (n : ℕ) (tail : List Bool):BitStream.header.put n tail=head n++tail:=by
  change BitStream.unary (addressWidth (n+1)) (low (addressWidth (n+1)) n tail)=_
  rw [unary_prefix,low_prefix];simp only [head,List.append_assoc]
theorem var_put (q : Wire (Fin w) g) (tail : List Bool):
    ((address w).either (address g)).put q tail=varCode w g (indexName q)++tail:=by
  cases q with
  | inl x=>change false::low _ x.val tail=false::(_++tail);rw [low_prefix]
  | inr j=>change true::low _ j.val tail=true::(_++tail);rw [low_prefix]
theorem signed_literals (C : Clause (Wire (Fin w) g)) (tail : List Bool):
    putList (((address w).either (address g)).pair .flag) C tail=
      (C.map (fun p=>(indexName p.1,p.2))).flatMap (literalCode w g)++false::tail:=by
  induction C with
  | nil=>rfl
  | cons p C ih=>
    change true::(((address w).either (address g)).put p.1 (p.2::putList _ C tail))=_
    rw [var_put,ih];simp only [List.map_cons,List.flatMap_cons,literalCode,List.cons_append,List.nil_append,List.append_assoc]
theorem signed_formula (F : CNF (Wire (Fin w) g)) (tail : List Bool):
    (BitStream.formula ((address w).either (address g))).put F tail=
      (rename indexName F).flatMap (clauseCode w g)++false::tail:=by
  induction F with
  | nil=>rfl
  | cons c F ih=>
    change true::putList _ c ((BitStream.formula _).put F tail)=_
    rw [signed_literals,ih];simp only [rename,List.map_cons,List.flatMap_cons,clauseCode,List.cons_append,List.nil_append,List.append_assoc]

theorem canonical (c : Circuit (Fin w)):
    file w c.gates (rename indexName (CircuitEncoding.formula c))=IndexedCNF.file.bits ⟨w,c.gates,CircuitEncoding.formula c⟩:=by
  change _=BitStream.header.put w (BitStream.header.put c.gates ((BitStream.formula _).put _ []))
  rw [heading,heading,signed_formula];rfl
theorem parsed (c : Circuit (Fin w)):
    IndexedCNF.file.parse (file w c.gates (rename indexName (CircuitEncoding.formula c)))=some (⟨w,c.gates,CircuitEncoding.formula c⟩,[]):=by
  rw [canonical];exact BitStream.Codec.parse_bits .. 

end Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.GateCNF.parsed

