import Paper7.DNNFExplicitPrintedEdges

namespace Paper7.DNNF.Explicit.CounterBank.Template
open WordSimulation.MultiTape.CounterCode Stmt

structure Printer where
  emit : Bool→Stmt Token 12
  code : Printed.Edge→List Token
  runs (e : Env) (u gap t : ℕ) (out : List Token) (axis : Bool)
      (hx : e.x≤e.modulus) (hy : e.y≤e.modulus) (hu : u≤e.modulus) :
    ∃c,c≤100*(e.modulus+1) ∧ Does (emit axis) (bank e u gap t out) c
      (bank e u gap t (out++code ((e.x,e.y),if axis then (u,e.y) else (e.x,u))))

def pointCode (P : Printer) (e : Env) (u : ℕ) (axis : Bool) :=
  P.code ((e.x,e.y),if axis then (u,e.y) else (e.x,u))

def maybeEdge (P : Printer) (g : Gate) (axis : Bool) : Stmt Token 12 := .cond g.index .skip (P.emit axis)
def guardedCode (P : Printer) (e : Env) (u : ℕ) (g : Gate) (axis : Bool) : List Token :=
  if g.value e=0 then [] else pointCode P e u axis

theorem maybe_run (P : Printer) (e : Env) (u gap t : ℕ) (out : List Token) (g : Gate) (axis : Bool)
    (hx : e.x≤e.modulus) (hy : e.y≤e.modulus) (hu : u≤e.modulus) :
    ∃c,c≤100*(e.modulus+1)+2 ∧ Does (maybeEdge P g axis) (bank e u gap t out) c
      (bank e u gap t (out++guardedCode P e u g axis)) := by
  by_cases zero:g.value e=0
  · refine ⟨2,by omega,?_⟩
    simpa only [maybeEdge,guardedCode,if_pos zero,List.append_nil] using
      (Does.yes (by simpa using zero) (Does.skip (bank e u gap t out)) :
        Does (.cond g.index .skip (P.emit axis)) (bank e u gap t out) 2 (bank e u gap t out))
  · obtain ⟨c,bound,actual⟩:=P.runs e u gap t out axis hx hy hu
    refine ⟨1+c,by omega,?_⟩
    simpa only [maybeEdge,guardedCode,if_neg zero] using Does.no (by simpa using zero) actual

def expression (P : Printer) (bs : List Bool) (b : Bool) (g : Gate) (axis : Bool) : Stmt Token 12 :=
  .seq (sumProgram bs b) (.seq (maybeEdge P g axis) clearWork)

theorem expression_run (P : Printer) (e : Env) (bs : List Bool) (b : Bool) (g : Gate) (axis : Bool)
    (out : List Token) (hx : e.x<e.modulus) (hy : e.y<e.modulus) (short : bs.length≤2) :
    ∃c,c≤256*(e.modulus+1)^2 ∧ Does (expression P bs b g axis) (bank e 0 0 0 out) c
      (bank e 0 0 0 (out++guardedCode P e ((inputSum e bs+b.toNat)%e.modulus) g axis)) := by
  let u:=(inputSum e bs+b.toNat)%e.modulus
  have small:u<e.modulus:=Nat.mod_lt _ (by omega)
  obtain ⟨a,ha,first⟩:=sum_run e bs b out hx hy short
  obtain ⟨c,hc,second⟩:=maybe_run P e u (e.modulus-u) 0 out g axis hx.le hy.le small.le
  have third:=clear_run e u (out++guardedCode P e u g axis) small.le
  exact ⟨a+(c+(2*e.modulus+2)),by nlinarith,Does.seq first (Does.seq second third)⟩

def vertexProgram (P : Printer) : Stmt Token 12 :=
  .seq (expression P [false] true .shift true)
    (.seq (expression P [true] true .shift false)
      (.seq (expression P [false,true] false .y true) (expression P [false,true] false .x false)))

def vertexCode (P : Printer) (e : Env) : List Token :=
  guardedCode P e ((e.x+1)%e.modulus) .shift true ++
    (guardedCode P e ((e.y+1)%e.modulus) .shift false ++
      (guardedCode P e ((e.x+e.y)%e.modulus) .y true ++
        guardedCode P e ((e.x+e.y)%e.modulus) .x false))

theorem vertex_run (P : Printer) (e : Env) (out : List Token) (hx : e.x<e.modulus) (hy : e.y<e.modulus) :
    ∃c,c≤1024*(e.modulus+1)^2 ∧ Does (vertexProgram P) (bank e 0 0 0 out) c
      (bank e 0 0 0 (out++vertexCode P e)) := by
  obtain ⟨a,ha,A⟩:=expression_run P e [false] true .shift true out hx hy (by decide)
  simp only [inputSum,inputValue,Bool.false_eq_true,↓reduceIte,Bool.toNat_true,Nat.add_zero] at A
  let f:=guardedCode P e ((e.x+1)%e.modulus) .shift true
  obtain ⟨b,hb,B⟩:=expression_run P e [true] true .shift false (out++f) hx hy (by decide)
  simp only [inputSum,inputValue,↓reduceIte,Bool.toNat_true,Nat.add_zero] at B
  let g:=guardedCode P e ((e.y+1)%e.modulus) .shift false
  obtain ⟨c,hc,C⟩:=expression_run P e [false,true] false .y true ((out++f)++g) hx hy (by decide)
  simp only [inputSum,inputValue,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero] at C
  let h:=guardedCode P e ((e.x+e.y)%e.modulus) .y true
  obtain ⟨d,hd,D⟩:=expression_run P e [false,true] false .x false (((out++f)++g)++h) hx hy (by decide)
  simp only [inputSum,inputValue,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero] at D
  refine ⟨a+(b+(c+d)),by nlinarith,?_⟩
  simpa only [vertexProgram,vertexCode,f,g,h,List.append_assoc] using Does.seq A (Does.seq B (Does.seq C D))

#print axioms vertex_run
end Paper7.DNNF.Explicit.CounterBank.Template
