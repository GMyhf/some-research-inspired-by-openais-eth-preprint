import Paper7.WordMultiTapeTableauProgram
import Paper7.WordMultiTapeRelativeValidity

/-! One fixed ordinary machine prints the complete clocked source
circuit from the unary input length. Its true run bounds the gate
count and wire file. The circuit itself takes the unpadded source
bits and produces every actual final register, head flag and data bit. -/
namespace Paper7.WordSimulation.MultiTape.UniformTableau.Fixed
open CounterCode.Stmt.Emitter BooleanTree Interpreter

def lengthTerm : Term 1:=.var 0
def values (n : ℕ) (_ : Fin 1):=n
def power (x : Term d) : ℕ→Term d
  | 0=>.constant 1 | e+1=>(power x e).times x
theorem power_value (x : Term d) (e : ℕ) (v : Fin d→ℕ) : (power x e).eval v=(x.eval v)^e:=by
  induction e with | zero=>rfl | succ e ih=>simp only [power,Term.times_value,ih,pow_succ]
def polynomial (C e : ℕ):=(Term.constant C).times (power (lengthTerm.plus (.constant 1)) e)
theorem polynomial_value (C e n : ℕ): (polynomial C e).eval (values n)=C*(n+1)^e:=by
  simp only [polynomial,Term.times_value,power_value];rfl

def windowWidth (clock : Term 1) (n : ℕ):=(window lengthTerm clock).eval (values n)
def space (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ):=(memWidth M ctrl lengthTerm clock).eval (values n)
def rowsFor (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ):=(program M ctrl lengthTerm clock).rows (values n)
def gates (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ):=RelativeSSA.rawGates n (space M ctrl clock n) (rowsFor M ctrl clock n)
def writer (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1):=
  RelativeSSA.rawPrinter lengthTerm (memWidth M ctrl lengthTerm clock) (program M ctrl lengthTerm clock)
def machine (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1):=
  UnaryLoader.fromUnary (sourceCode (writer M ctrl clock)) RelativeSSA.digits .blank
def input (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ):=
  UnaryLoader.input (b:=17) (sourceCode (writer M ctrl clock)) (rawValues (writer M ctrl clock).scratch (values n))
def net (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ):=RelativeSSA.rawCircuit n (space M ctrl clock n) (gates M ctrl clock n)
def addr (clock : Term 1) (n : ℕ) (c : Col q k 2 (windowWidth clock n)):=
  loc (rowBase n (clock.eval (values n)) q k 2 (windowWidth clock n)) (windowWidth clock n) c
theorem below_space (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ) :
    n≤space M ctrl clock n ∧ ∀c : Col q k 2 (windowWidth clock n),addr clock n c<space M ctrl clock n:=by
  have end_:=ends_at M ctrl lengthTerm clock (values n)
  change n+_=_ at end_
  change n≤(scratch q k lengthTerm clock).eval (values n)+_ ∧ ∀c,addr clock n c<(scratch q k lengthTerm clock).eval (values n)+_
  constructor
  · omega
  · intro c
    have bound:=col_lt (rowBase n (clock.eval (values n)) q k 2 (windowWidth clock n)) (windowWidth clock n) c
    have limit : addr clock n c<(scratch q k lengthTerm clock).eval (values n):=by
      simp only [scratch,Term.plus,Term.eval,Bin.eval,base_value,cell_count];exact bound
    exact limit.trans_le (Nat.le_add_right ..)

def port (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ) (c : Col q k 2 (windowWidth clock n)) :
    Fin (space M ctrl clock n):=⟨addr clock n c,(below_space M ctrl clock n).2 c⟩

theorem meaning (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) (n : ℕ) (x : Fin n→Bool) (c : Col q k 2 (windowWidth clock n)) :
    (net M ctrl clock n).run x (port M ctrl clock n c)=
      pin (-(clock.eval (values n):ℤ)) (MultiTape.run M (initial (binaryStart ctrl k n) x) (clock.eval (values n))) c:=by
  have raw:=RelativeSSA.raw_value x _ (below_space M ctrl clock n).1 (rowsFor M ctrl clock n)
  obtain ⟨i,position_,val⟩:=final_bits M ctrl lengthTerm clock (values n) x c
  have equal : i=port M ctrl clock n c:=Fin.ext position_
  rw [equal] at val
  exact (congrFun raw (port M ctrl clock n c)).trans val

theorem uniform (M : Machine q k 2) (ctrl : Fin q→Bool) (clock : Term 1) :
    ∃C e : ℕ,∀n,∃t,t≤C*(n+1)^e ∧
      let P:=writer M ctrl clock
      let G:=gates M ctrl clock n
      let out:=Fin.last (1+P.scratch)
      let S:=MultiTape.run (machine M ctrl clock) (input M ctrl clock n) t
      S.head out=((RelativeSSA.file G).length:ℤ) ∧
      (∀z j,S.tape out z j.castSucc=RelativeSSA.digits (Streaming.sym .blank (RelativeSSA.file G) z) j) ∧
      (machine M ctrl clock).table[code (read S)]=none ∧
      RelativeSSA.parse (.first 0) (RelativeSSA.file G)=some G ∧ RelativeSSA.Valid (n+1) G ∧
      G.length≤(RelativeSSA.file G).length ∧ (RelativeSSA.file G).length≤t ∧
      ∀(x : Fin n→Bool) (c : Col q k 2 (windowWidth clock n)),(net M ctrl clock n).run x (port M ctrl clock n c)=
        pin (-(clock.eval (values n):ℤ)) (MultiTape.run M (initial (binaryStart ctrl k n) x) (clock.eval (values n))) c:=by
  let P:=writer M ctrl clock
  obtain ⟨C,e,poly⟩:=uniform_cost P
  refine ⟨C,e,?_⟩;intro n
  obtain ⟨t,ht,_,len,bytes,halt⟩:=ordinary P RelativeSSA.digits .blank RelativeSSA.blank_digits (values n) n (fun _=>le_rfl)
  have file_ : P.text (values n)=RelativeSSA.file (gates M ctrl clock n):=RelativeSSA.printed_raw .. 
  rw [file_] at len bytes
  let out:=Fin.last (1+P.scratch)
  let S:=MultiTape.run (machine M ctrl clock) (input M ctrl clock n) t
  have right := (reach (machine M ctrl clock) (input M ctrl clock n) t out).2
  change S.head out≤0+(t:ℤ) at right
  change S.head out=((RelativeSSA.file (gates M ctrl clock n)).length:ℤ) at len
  rw [len] at right
  exact ⟨t,ht.trans (poly n),len,bytes,halt,RelativeSSA.reads _,RelativeSSA.raw_valid n (space M ctrl clock n) (rowsFor M ctrl clock n),RelativeSSA.contains_gates _,by omega,meaning M ctrl clock n⟩

end Paper7.WordSimulation.MultiTape.UniformTableau.Fixed
#print axioms Paper7.WordSimulation.MultiTape.UniformTableau.Fixed.uniform
