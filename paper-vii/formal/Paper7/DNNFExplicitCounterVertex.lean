import Paper7.DNNFExplicitCounterEmit

namespace Paper7.DNNF.Explicit.CounterBank
open WordSimulation.MultiTape.CounterCode Stmt

inductive Gate where
  | x | y | shift

def Gate.index : Gate→Fin 12 | .x=>1 | .y=>2 | .shift=>11
def Gate.value (e : Env) : Gate→ℕ | .x=>e.x | .y=>e.y | .shift=>e.modulus-1

@[simp] theorem gate_read (e : Env) (u gap t : ℕ) (out : List Token) (g : Gate) :
    (bank e u gap t out).reg g.index=g.value e := by cases g <;> rfl

def maybeEdge (g : Gate) (axis : Bool) : Stmt Token 12 := .cond g.index .skip (writeEdge axis)
def guardedCode (e : Env) (u : ℕ) (g : Gate) (axis : Bool) : List Token :=
  if g.value e=0 then [] else pointCode e u axis

theorem maybe_run (e : Env) (u gap t : ℕ) (out : List Token) (g : Gate) (axis : Bool)
    (hx : e.x≤e.modulus) (hy : e.y≤e.modulus) (hu : u≤e.modulus) :
    ∃c,c≤40*e.modulus+18 ∧ Does (maybeEdge g axis) (bank e u gap t out) c
      (bank e u gap t (out++guardedCode e u g axis)) := by
  by_cases zero:g.value e=0
  · refine ⟨2,by omega,?_⟩
    simpa only [maybeEdge,guardedCode,if_pos zero,List.append_nil] using
      (Does.yes (by simpa using zero) (Does.skip (bank e u gap t out)) :
        Does (.cond g.index .skip (writeEdge axis)) (bank e u gap t out) 2 (bank e u gap t out))
  · obtain ⟨c,bound,actual⟩:=edge_run e u gap t out axis hx hy hu
    refine ⟨1+c,by omega,?_⟩
    simpa only [maybeEdge,guardedCode,if_neg zero] using Does.no (by simpa using zero) actual

def expression (bs : List Bool) (b : Bool) (g : Gate) (axis : Bool) : Stmt Token 12 :=
  .seq (sumProgram bs b) (.seq (maybeEdge g axis) clearWork)

theorem expression_run (e : Env) (bs : List Bool) (b : Bool) (g : Gate) (axis : Bool)
    (out : List Token) (hx : e.x<e.modulus) (hy : e.y<e.modulus) (short : bs.length≤2) :
    ∃c,c≤128*(e.modulus+1)^2 ∧ Does (expression bs b g axis) (bank e 0 0 0 out) c
      (bank e 0 0 0 (out++guardedCode e ((inputSum e bs+b.toNat)%e.modulus) g axis)) := by
  let u:=(inputSum e bs+b.toNat)%e.modulus
  have small:u<e.modulus:=Nat.mod_lt _ (by omega)
  obtain ⟨a,ha,first⟩:=sum_run e bs b out hx hy short
  obtain ⟨c,hc,second⟩:=maybe_run e u (e.modulus-u) 0 out g axis hx.le hy.le small.le
  have third:=clear_run e u (out++guardedCode e u g axis) small.le
  exact ⟨a+(c+(2*e.modulus+2)),by nlinarith,Does.seq first (Does.seq second third)⟩

def vertexProgram : Stmt Token 12 :=
  .seq (expression [false] true .shift true)
    (.seq (expression [true] true .shift false)
      (.seq (expression [false,true] false .y true) (expression [false,true] false .x false)))

def vertexCode (e : Env) : List Token :=
  guardedCode e ((e.x+1)%e.modulus) .shift true ++
    (guardedCode e ((e.y+1)%e.modulus) .shift false ++
      (guardedCode e ((e.x+e.y)%e.modulus) .y true ++
        guardedCode e ((e.x+e.y)%e.modulus) .x false))

theorem vertex_run (e : Env) (out : List Token) (hx : e.x<e.modulus) (hy : e.y<e.modulus) :
    ∃c,c≤512*(e.modulus+1)^2 ∧ Does vertexProgram (bank e 0 0 0 out) c
      (bank e 0 0 0 (out++vertexCode e)) := by
  obtain ⟨a,ha,A⟩:=expression_run e [false] true .shift true out hx hy (by decide)
  simp only [inputSum,inputValue,Bool.false_eq_true,↓reduceIte,Bool.toNat_true,Nat.add_zero] at A
  let f:=guardedCode e ((e.x+1)%e.modulus) .shift true
  obtain ⟨b,hb,B⟩:=expression_run e [true] true .shift false (out++f) hx hy (by decide)
  simp only [inputSum,inputValue,↓reduceIte,Bool.toNat_true,Nat.add_zero] at B
  let g:=guardedCode e ((e.y+1)%e.modulus) .shift false
  obtain ⟨c,hc,C⟩:=expression_run e [false,true] false .y true ((out++f)++g) hx hy (by decide)
  simp only [inputSum,inputValue,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero] at C
  let h:=guardedCode e ((e.x+e.y)%e.modulus) .y true
  obtain ⟨d,hd,D⟩:=expression_run e [false,true] false .x false (((out++f)++g)++h) hx hy (by decide)
  simp only [inputSum,inputValue,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero] at D
  refine ⟨a+(b+(c+d)),by nlinarith,?_⟩
  simpa only [vertexProgram,vertexCode,f,g,h,List.append_assoc] using Does.seq A (Does.seq B (Does.seq C D))

#print axioms expression_run
#print axioms vertex_run
end Paper7.DNNF.Explicit.CounterBank
