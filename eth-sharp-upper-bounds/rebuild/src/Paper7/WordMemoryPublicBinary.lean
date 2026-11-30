import Paper7.WordMemoryPublicSortClock
import Paper7.NativeBinaryWords

/-! Little-endian shortest binary numerals use the same measured
dyadic-loop printer. It computes each digit from its public numerator
and power-of-two mask and also produces the old self-delimiting header. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open BitStream MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

def maskTest (mask x : Term k):Test k:=
  .some_ (x.plus (.constant 1)) (.some_ mask.up
    (.eq ((mask.up.up.times ((index.up.times (.constant 2)).plus (.constant 1))).plus index) x.up.up))

theorem quotient_bit (x p : ℕ) (pos:0<p):
    (∃j<x+1,∃r<p,p*(j*2+1)+r=x)↔x/p%2=1:=by
  constructor
  · rintro ⟨j,_,r,small,rfl⟩;rw [Nat.mul_add_div pos,Nat.div_eq_of_lt small];omega
  · intro odd
    let q:=x/p
    have bound:=Nat.div_le_self x p
    refine ⟨q/2,by dsimp [q];omega,x%p,Nat.mod_lt _ pos,?_⟩
    have pair:q/2*2+1=q:=by change q%2=1 at odd;omega
    rw [pair];exact Nat.div_add_mod x p

theorem mask_correct (mask x : Term k) (v : Fin k→ℕ) (eq:mask.eval v=slots j):
    (maskTest mask x).holds v↔(x.eval v).testBit j=true:=by
  simp only [maskTest,Test.holds,Term.lifted,Term.plus,Term.eval,Bin.eval,Term.times_value,index_value]
  rw [quotient_bit _ _ (eq ▸ slots_pos j),eq,slots_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

def numeral (zero one : Z) (x : Term k):Printer Z k:=
  dyadicLoop false (x.plus (.constant 1)) ((maskTest index x.up).select (letter one) (letter zero))

theorem power_cut (x : ℕ) : dyads (x+1)=(List.range (addressWidth (x+1))).map slots:=by
  let w:=addressWidth (x+1)
  have lo:x+1≤slots w:=by rw [slots_pow];exact Nat.le_pow_clog (by decide) _
  rw [←dyads_slots];change dyads (x+1)=dyads (slots w)
  have no:((List.range (slots w-(x+1))).map (x+1+·)).filter (fun i=>decide (dyadic i))=[]:=by
    apply List.filter_eq_nil_iff.mpr;intro i hi;rcases List.mem_map.mp hi with ⟨j,hj,rfl⟩
    have high:x+1+j<slots w:=by have:=List.mem_range.mp hj;omega
    rw [decide_eq_true_eq];rintro d
    obtain ⟨l,eq⟩:=(power_iff _).mp d
    have lt:l<w:=by by_contra! h;have q:slots w≤slots l:=by simpa only [slots_pow] using Nat.pow_le_pow_right (by decide : 0<2) h
                    omega
    have cap:x+1≤2^l:=by rw [←slots_pow,←eq];omega
    have ge:w≤l:=by exact (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr cap
    omega
  have split:dyads ((x+1)+(slots w-(x+1)))=dyads (x+1)++((List.range (slots w-(x+1))).map (x+1+·)).filter (fun i=>decide (dyadic i)):=by
    unfold dyads;rw [(show List.range ((x+1)+(slots w-(x+1)))=_ from List.range_add),List.filter_append]
  rw [show slots w=(x+1)+(slots w-(x+1)) by omega,split,no,List.append_nil]

theorem numeral_text (zero one : Z) (x : Term k) (v : Fin k→ℕ):
    (numeral zero one x).text v=(BitStream.low (addressWidth (x.eval v+1)) (x.eval v) []).map (fun b=>if b then one else zero):=by
  classical
  rw [numeral,dyadic_text];simp only [Bool.false_eq_true,if_false,Term.plus,Term.eval,Bin.eval,power_cut,List.flatMap_map]
  rw [NativeBinary.low_digits];let w:=addressWidth (x.eval v+1)
  have ll:(List.ofFn (fun i : Fin w=>(x.eval v).testBit i.val))=(List.range w).map (fun i=>(x.eval v).testBit i):=by
    apply List.ext_getElem
    · simp
    · intro i _ _;simp
  change _=(List.ofFn (fun i : Fin w=>(x.eval v).testBit i.val)).map _
  rw [ll,List.map_map,←List.flatMap_singleton' ((List.range w).map _),List.flatMap_map]
  apply List.flatMap_congr;intro d _
  rw [Test.selected];simp only [mask_correct _ _ _ (index_value v (slots d)),Term.lifted,letter]
  simp only [Function.comp_apply];cases (x.eval v).testBit d <;>rfl

def unaryWord (zero one : Z) (x : Term k):Printer Z k:=withTerm x (field (Fin.last k) one zero)

theorem unary_list (x : ℕ) (tail : List Bool):BitStream.unary x tail=List.replicate x true++false::tail:=by
  induction x with | zero=>rfl | succ x h=>simp [BitStream.unary,h,List.replicate_succ]
theorem unary_text (zero one : Z) (x : Term k) (v : Fin k→ℕ):
    (unaryWord zero one x).text v=List.replicate (x.eval v) one++[zero]:=by
  rw [unaryWord,term_value,field_value];simp [extend]

def headerWord (zero one : Z) (x : Term k):Printer Z k:=
  Counted.withLength (dyadicLoop false (x.plus (.constant 1)) (letter ()))
    (append (unaryWord zero one index) (numeral zero one x.up))

theorem header_text (zero one : Z) (x : Term k) (v : Fin k→ℕ):
    (headerWord zero one x).text v=(header.bits (x.eval v)).map (fun b=>if b then one else zero):=by
  let w:=addressWidth (x.eval v+1)
  have len:((dyadicLoop false (x.plus (.constant 1)) (letter ())).text v).length=w:=by
    rw [dyadic_text];simp [Term.plus,Term.eval,Bin.eval,power_cut,letter,List.length_flatMap,Function.comp_def,w]
  change (append _ _).text (extend v _) = _
  rw [len];change (unaryWord zero one index).text (extend v w)++(numeral zero one x.up).text (extend v w)=_
  rw [unary_text,index_value,numeral_text,Term.lifted]
  simp [BitStream.header,Codec.bits,unary_list,List.map_replicate,w]

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.header_text
