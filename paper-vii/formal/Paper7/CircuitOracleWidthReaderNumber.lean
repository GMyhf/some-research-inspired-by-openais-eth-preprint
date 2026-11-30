import Paper7.CircuitOracleWidthReaderDigit
import Paper7.CircuitLanguageShortSyntax

/-! Decode every digit of the user-specified width machine's genuine
binary output. On a canonical field the resulting head position is
exactly w, including the zero numeral, and the source head is on the
first retained row bit. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.WidthReader
open Preparation Control WordSimulation.MultiTape
def parser := (Piece.ofCode readHead).thenDo word
def price (v h : ℕ) := h+1+1+h*(10*v+5+2)

theorem loop (l v tail : Word) (A : Word→Bool) : let x:=Fields.word (l++(v++tail))
    Runs word x A (data l.length 0 v.length) (data (l.length+v.length) (Bounded.value v 0) 0)
      (v.length*(10*Bounded.value v 0+5+2)) := by
  let x:=Fields.word (l++(v++tail))
  let d j:=data (l.length+j) (partValue v j) (v.length-j)
  have pos (j : ℕ) (hi : j<v.length) : guardAt more x (d j)=true := by
    change (!decide (v.length-j=0))=true
    simp [show v.length-j≠0 by omega]
  have done : guardAt more x (d v.length)=false := by
    change (!decide (v.length-v.length=0))=false
    simp
  have path (j : ℕ) (hi : j<v.length) : Runs body x A (d j) (d (j+1)) (10*Bounded.value v 0+5) := by
    let z:=v[j]
    let a:=l++v.take j
    let b:=v.drop (j+1)++tail
    have src : a++z::b=l++(v++tail) := by
      dsimp [a,b,z]
      simp only [List.append_assoc,←List.cons_append,List.getElem_cons_drop]
      rw [←List.append_assoc (v.take j) (v.drop j) tail,List.take_append_drop]
    have len : a.length=l.length+j := by simp [a,Nat.min_eq_left hi.le]
    have joined:=digit a b A z (partValue v j) (v.length-(j+1))
    change Runs body (Fields.word (a++z::b)) A _ _ _ at joined
    rw [src,len,show v.length-(j+1)+1=v.length-j by omega] at joined
    have N:=run_more joined (Nat.add_le_add_right (Nat.mul_le_mul_left 10 (prefix_le v j)) 5)
    simpa only [d,prefix_succ v j hi,Nat.add_assoc,x,z] using N
  have U:=rounds more body x A v.length (10*Bounded.value v 0+5) d pos done path
  simpa [word,d,partValue,Bounded.value] using U

theorem canonical (w : ℕ) : Bounded.value (BinaryLength.digits w) 0=w := by
  rw [Bounded.shifted,Nat.zero_mul,Nat.zero_add]
  have H : CircuitEncoding.Code.readNumber (Fields.width w) (BinaryLength.digits w)=some (w,[]) := by
    simpa only [BinaryLength.digits,List.append_nil] using CircuitEncoding.Code.read_field (Fields.width w) w (Fields.width_pos w) []
  exact ((ShortSyntax.full_width ..).mp H).2.symm

theorem computed (w : ℕ) (x : Word) (A : Word→Bool) : let v:=BinaryLength.digits w
    Runs parser (Fields.word (Tagged.pairWord v x)) A Data.empty
      (data (2*v.length+1) w 0) (price w v.length) := by
  let v:=BinaryLength.digits w
  have H:=opened v x A
  have W:=loop (Fields.unary v.length) v x A
  rw [show (Fields.unary v.length).length=v.length+1 by simp [Fields.unary],canonical] at W
  have both:=run_join H W
  simpa only [parser,price,show v.length+1+v.length=2*v.length+1 by omega] using both

end Paper7.CircuitLanguages.Relativized.Counter.WidthReader
#print axioms Paper7.CircuitLanguages.Relativized.Counter.WidthReader.computed
