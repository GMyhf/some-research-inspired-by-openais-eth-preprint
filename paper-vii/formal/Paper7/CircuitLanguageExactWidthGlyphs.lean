import Paper7.CircuitOracleGatePrinterRepeat
import Paper7.CircuitOracleCountBank
import Paper7.NativeArithmeticTransposeAlphabet

/-! Print the seven physical bits of each repeated native glyph. The
runtime repetition count is copied out of an actual unary register. -/
namespace Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
open Relativized Relativized.Counter WordSimulation.MultiTape CounterCode CounterCode.Stmt NativeBoolean
open Counter.CountBank

def bytes (g : Symbol) : Word:=List.ofFn (NativeArithmeticFile.Transpose.alphabet.put (some g))
theorem bytes_length (g : Symbol):(bytes g).length=7:=List.length_ofFn
def copies (g : Symbol) (n : ℕ):Word:=(List.replicate n g).flatMap bytes
def repeatCode (g : Symbol) (i : Fin k):Stmt Bool k:=.loop i (.seq (.dec i) (Counter.literal (bytes g)))

theorem repeated (g : Symbol) (s : Store Bool k) (i : Fin k) (v : ℕ) (out : Word):
    Does (repeatCode g i) (GatePrinter.work s i v out) (10*v+1) (GatePrinter.work s i 0 (out++copies g v)):=by
  induction v generalizing out with
  | zero=>simpa [repeatCode,copies] using (Does.stop (i:=i) (a:=.seq (.dec i) (Counter.literal (bytes g)))
      (s:=GatePrinter.work s i 0 out) (by simp [GatePrinter.work,Store.set,update]))
  | succ v ih=>
    let a:=GatePrinter.work s i (v+1) out
    let b:=GatePrinter.work s i v out
    have eq:a.set i (a.reg i-1)=b:=by
      apply Store.extensional
      · intro j;by_cases same:j=i <;>simp [a,b,GatePrinter.work,Store.set,update,same]
      · rfl
    have dec_:Does (.dec i) a 1 b:=eq ▸ Does.dec a i
    have lit_:Does (Counter.literal (bytes g)) b 8 (GatePrinter.work s i v (out++bytes g)):=by
      simpa only [bytes_length] using print_literal (bytes g) b
    have h:=Does.again (show a.reg i≠0 by simp [a,GatePrinter.work,Store.set,update]) (Does.seq dec_ lit_) (ih (out++bytes g))
    rw [show 10*(v+1)+1=1+(1+8)+(10*v+1) by omega]
    simpa only [repeatCode,copies,List.replicate_succ,List.flatMap_cons,List.append_assoc] using h

def kept (g : Symbol) (i : Fin 13):Stmt Bool 13:=(copyAdd i 4 5).seq (repeatCode g 4)
theorem retained (g : Symbol) (s : Wide) (i : Fin 13) (a:i≠4) (b:i≠5) (z:s.reg 4=0) (q:s.reg 5=0):
    Does (kept g i) s (17*s.reg i+3) {s with out:=s.out++copies g (s.reg i)}:=by
  have cp:=copied s i 4 5 a b (by decide) q
  have emit_:=repeated g s 4 (s.reg i) s.out
  have start:GatePrinter.work s 4 (s.reg i) s.out=s.set 4 (s.reg 4+s.reg i):=by rw [z,Nat.zero_add];rfl
  have stop:GatePrinter.work s 4 0 (s.out++copies g (s.reg i))={s with out:=s.out++copies g (s.reg i)}:=by
    rw [GatePrinter.work,←z,set_self]
  rw [start,stop] at emit_
  simpa only [kept,show 7*s.reg i+2+(10*s.reg i+1)=17*s.reg i+3 by omega] using Does.seq cp emit_

inductive Span where | length | width | one
def Span.word (a : Span) (g : Symbol) (n m : ℕ):Word:=match a with | .length=>copies g n | .width=>copies g m | .one=>bytes g
def Span.code (a : Span) (g : Symbol):Stmt Bool 13:=match a with | .length=>kept g 11 | .width=>kept g 10 | .one=>Counter.literal (bytes g)
def Span.fee (a : Span) (n m : ℕ):ℕ:=match a with | .length=>17*n+3 | .width=>17*m+3 | .one=>8

theorem Span.does (a : Span) (g : Symbol) (n m : ℕ) (out : Word):
    Does (a.code g) (bank n m 0 (empty out)) (a.fee n m) (bank n m 0 (empty (out++a.word g n m))):=by
  let s:=bank n m 0 (empty out)
  cases a with
  | length=>exact retained g s 11 (by decide) (by decide) rfl rfl
  | width=>exact retained g s 10 (by decide) (by decide) rfl rfl
  | one=>simpa only [Span.code,Span.word,Span.fee,bytes_length] using print_literal (bytes g) s

abbrev Head:=List (Span×Symbol)
def code_:Head→Stmt Bool 13 | []=>.skip | h::t=>(h.1.code h.2).seq (code_ t)
def word_:Head→ℕ→ℕ→Word | [],_,_=>[] | h::t,n,m=>h.1.word h.2 n m++word_ t n m
def price:Head→ℕ→ℕ→ℕ | [],_,_=>1 | h::t,n,m=>h.1.fee n m+price t n m

theorem header_run (p : Head) (n m : ℕ) (out : Word):
    Does (code_ p) (bank n m 0 (empty out)) (price p n m) (bank n m 0 (empty (out++word_ p n m))):=by
  induction p generalizing out with
  | nil=>simpa only [code_,word_,price,List.append_nil] using Does.skip (bank n m 0 (empty out))
  | cons h p ih=>simpa only [code_,word_,price,List.append_assoc] using Does.seq (h.1.does h.2 n m out) (ih (out++h.1.word h.2 n m))

def head_:Head:=[(.width,.tick),(.length,.divider),(.one,.divider),(.length,.divider),(.width,.divider),
    (.one,.finish .mul),(.length,.literal true),(.one,.literal false)]
theorem price_head (n m : ℕ):price head_ n m=51*n+34*m+40:=by
  simp only [head_,price,Span.fee];omega

end Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth
#print axioms Paper7.CircuitLanguages.Preparation.CountCompiler.ExactWidth.header_run
