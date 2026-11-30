import Paper7.DNNFExplicitCounterTemplate

namespace Paper7.DNNF.Explicit.CounterBank.Template
open WordSimulation.MultiTape.CounterCode Stmt

def point (P : Printer) (N x y : ℕ) : List Token := vertexCode P ⟨N,x,y,0,0⟩
def rowCode (P : Printer) (N x : ℕ) : List Token := (List.range N).flatMap (point P N x)
def graphCode (P : Printer) (N : ℕ) : List Token := (List.range N).flatMap (rowCode P N)

theorem point_eq (P : Printer) (e : Env) : vertexCode P e=point P e.modulus e.x e.y := rfl

def rowStep (P : Printer) : Stmt Token 12 := .seq (vertexProgram P) (.seq (.inc 2) (.dec 4))
def rowProgram (P : Printer) : Stmt Token 12 := .loop 4 (rowStep P)

theorem row_step (P : Printer) (N x y rows remaining : ℕ) (out : List Token) (hx : x<N) (hy : y<N) :
    ∃c,c≤1024*(N+1)^2+2 ∧ Does (rowStep P) (bank ⟨N,x,y,rows,remaining+1⟩ 0 0 0 out) c
      (bank ⟨N,x,y+1,rows,remaining⟩ 0 0 0 (out++point P N x y)) := by
  obtain ⟨c,bound,first⟩:=vertex_run P ⟨N,x,y,rows,remaining+1⟩ out hx hy
  change c≤1024*(N+1)^2 at bound
  rw [point_eq P] at first
  let printed:=out++point P N x y
  let A:=bank ⟨N,x,y,rows,remaining+1⟩ 0 0 0 printed
  let B:=bank ⟨N,x,y+1,rows,remaining+1⟩ 0 0 0 printed
  have second:Does (.inc 2) A 1 B:=by
    convert Does.inc A 2 using 1
    ext j
    · fin_cases j <;> simp [A,B,bank,update]
    · rfl
  have third:Does (.dec 4) B 1 (bank ⟨N,x,y+1,rows,remaining⟩ 0 0 0 printed):=by
    convert Does.dec B 4 using 1
    ext j
    · fin_cases j <;> simp [B,bank,update]
    · rfl
  exact ⟨c+2,by omega,Does.seq first (Does.seq second third)⟩

theorem row_run (P : Printer) (N x rows : ℕ) (out : List Token) (hx : x<N) :
    ∃c,c≤(1024*(N+1)^2+3)*N+1 ∧ Does (rowProgram P) (bank ⟨N,x,0,rows,N⟩ 0 0 0 out) c
      (bank ⟨N,x,N,rows,0⟩ 0 0 0 (out++rowCode P N x)) := by
  let path:=fun j=>bank ⟨N,x,N-j,rows,j⟩ 0 0 0
    (out++(List.range (N-j)).flatMap (point P N x))
  have counter:∀j,j≤N→(path j).reg 4=j:=by intro j _;simp [path,bank]
  have descend (j : ℕ) (live : j<N) :
      ∃c,c≤1024*(N+1)^2+2 ∧ Does (rowStep P) (path (j+1)) c (path j):=by
    obtain ⟨c,bound,actual⟩:=row_step P N x (N-(j+1)) rows j
      (out++(List.range (N-(j+1))).flatMap (point P N x)) hx (by omega)
    have number:N-(j+1)+1=N-j:=by omega
    have printed:(out++(List.range (N-(j+1))).flatMap (point P N x))++point P N x (N-(j+1))=
        out++(List.range (N-j)).flatMap (point P N x):=by
      rw [←number,List.range_succ,List.flatMap_append]
      simp [List.append_assoc]
    exact ⟨c,bound,by simpa only [path,number,printed] using actual⟩
  obtain ⟨c,bound,actual⟩:=bounded_countdown 4 (rowStep P) path N (1024*(N+1)^2+2) counter descend
  refine ⟨c,by simpa only [show 1+(1024*(N+1)^2+2)=1024*(N+1)^2+3 by omega] using bound,?_⟩
  simpa [rowProgram,path,rowCode] using actual

def outerStep (P : Printer) : Stmt Token 12 :=
  .seq (copyAdd 0 4 8) (.seq (rowProgram P) (.seq (clear 2) (.seq (.inc 1) (.dec 3))))
def outerProgram (P : Printer) : Stmt Token 12 := .loop 3 (outerStep P)

theorem outer_step (P : Printer) (N x remaining : ℕ) (out : List Token) (hx : x<N) :
    ∃c,c≤(1024*(N+1)^2+3)*N+9*N+6 ∧
      Does (outerStep P) (bank ⟨N,x,0,remaining+1,0⟩ 0 0 0 out) c
        (bank ⟨N,x+1,0,remaining,0⟩ 0 0 0 (out++rowCode P N x)) := by
  let S:=bank ⟨N,x,0,remaining+1,0⟩ 0 0 0 out
  let A:=bank ⟨N,x,0,remaining+1,N⟩ 0 0 0 out
  have first:Does (copyAdd 0 4 8) S (7*N+2) A:=by
    convert copied S 0 4 8 (by decide) (by decide) (by decide) rfl using 1
    ext j
    · fin_cases j <;> simp [S,A,bank,Store.set,update]
    · rfl
  obtain ⟨c,bound,second⟩:=row_run P N x (remaining+1) out hx
  let printed:=out++rowCode P N x
  let B:=bank ⟨N,x,N,remaining+1,0⟩ 0 0 0 printed
  let C:=bank ⟨N,x,0,remaining+1,0⟩ 0 0 0 printed
  let D:=bank ⟨N,x+1,0,remaining+1,0⟩ 0 0 0 printed
  have third:Does (clear 2) B (2*N+1) C:=by
    convert cleared B 2 using 1
    ext j
    · fin_cases j <;> simp [B,C,bank,Store.set,update]
    · rfl
  have fourth:Does (.inc 1) C 1 D:=by
    convert Does.inc C 1 using 1
    ext j
    · fin_cases j <;> simp [C,D,bank,update]
    · rfl
  have fifth:Does (.dec 3) D 1 (bank ⟨N,x+1,0,remaining,0⟩ 0 0 0 printed):=by
    convert Does.dec D 3 using 1
    ext j
    · fin_cases j <;> simp [D,bank,update]
    · rfl
  exact ⟨7*N+2+(c+(2*N+1+(1+1))),by omega,
    Does.seq first (Does.seq second (Does.seq third (Does.seq fourth fifth)))⟩

theorem outer_run (P : Printer) (N : ℕ) (out : List Token) :
    ∃c,c≤((1024*(N+1)^2+3)*N+9*N+7)*N+1 ∧
      Does (outerProgram P) (bank ⟨N,0,0,N,0⟩ 0 0 0 out) c
        (bank ⟨N,N,0,0,0⟩ 0 0 0 (out++graphCode P N)) := by
  let path:=fun j=>bank ⟨N,N-j,0,j,0⟩ 0 0 0
    (out++(List.range (N-j)).flatMap (rowCode P N))
  have counter:∀j,j≤N→(path j).reg 3=j:=by intro j _;simp [path,bank]
  have descend (j : ℕ) (live : j<N) :
      ∃c,c≤(1024*(N+1)^2+3)*N+9*N+6 ∧ Does (outerStep P) (path (j+1)) c (path j):=by
    obtain ⟨c,bound,actual⟩:=outer_step P N (N-(j+1)) j
      (out++(List.range (N-(j+1))).flatMap (rowCode P N)) (by omega)
    have number:N-(j+1)+1=N-j:=by omega
    have printed:(out++(List.range (N-(j+1))).flatMap (rowCode P N))++rowCode P N (N-(j+1))=
        out++(List.range (N-j)).flatMap (rowCode P N):=by
      rw [←number,List.range_succ,List.flatMap_append]
      simp [List.append_assoc]
    exact ⟨c,bound,by simpa only [path,number,printed] using actual⟩
  obtain ⟨c,bound,actual⟩:=bounded_countdown 3 (outerStep P) path N
    ((1024*(N+1)^2+3)*N+9*N+6) counter descend
  refine ⟨c,by simpa only [show 1+((1024*(N+1)^2+3)*N+9*N+6)=
    (1024*(N+1)^2+3)*N+9*N+7 by omega] using bound,?_⟩
  simpa [outerProgram,path,graphCode] using actual

#print axioms outer_run
end Paper7.DNNF.Explicit.CounterBank.Template
