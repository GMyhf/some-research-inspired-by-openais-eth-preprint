import Paper7.DNNFExplicitCounterVertex

namespace Paper7.DNNF.Explicit.CounterBank
open WordSimulation.MultiTape.CounterCode Stmt

def point (N x y : ℕ) : List Token := vertexCode ⟨N,x,y,0,0⟩
def rowCode (N x : ℕ) : List Token := (List.range N).flatMap (point N x)
def graphCode (N : ℕ) : List Token := (List.range N).flatMap (rowCode N)

theorem point_eq (e : Env) : vertexCode e=point e.modulus e.x e.y := rfl

def rowStep : Stmt Token 12 := .seq vertexProgram (.seq (.inc 2) (.dec 4))
def rowProgram : Stmt Token 12 := .loop 4 rowStep

theorem row_step (N x y rows remaining : ℕ) (out : List Token) (hx : x<N) (hy : y<N) :
    ∃c,c≤512*(N+1)^2+2 ∧ Does rowStep (bank ⟨N,x,y,rows,remaining+1⟩ 0 0 0 out) c
      (bank ⟨N,x,y+1,rows,remaining⟩ 0 0 0 (out++point N x y)) := by
  obtain ⟨c,bound,first⟩:=vertex_run ⟨N,x,y,rows,remaining+1⟩ out hx hy
  change c≤512*(N+1)^2 at bound
  rw [point_eq] at first
  let printed:=out++point N x y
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

theorem row_run (N x rows : ℕ) (out : List Token) (hx : x<N) :
    ∃c,c≤(512*(N+1)^2+3)*N+1 ∧ Does rowProgram (bank ⟨N,x,0,rows,N⟩ 0 0 0 out) c
      (bank ⟨N,x,N,rows,0⟩ 0 0 0 (out++rowCode N x)) := by
  let path:=fun j=>bank ⟨N,x,N-j,rows,j⟩ 0 0 0
    (out++(List.range (N-j)).flatMap (point N x))
  have counter:∀j,j≤N→(path j).reg 4=j:=by intro j _;simp [path,bank]
  have descend (j : ℕ) (live : j<N) :
      ∃c,c≤512*(N+1)^2+2 ∧ Does rowStep (path (j+1)) c (path j):=by
    obtain ⟨c,bound,actual⟩:=row_step N x (N-(j+1)) rows j
      (out++(List.range (N-(j+1))).flatMap (point N x)) hx (by omega)
    have number:N-(j+1)+1=N-j:=by omega
    have printed:(out++(List.range (N-(j+1))).flatMap (point N x))++point N x (N-(j+1))=
        out++(List.range (N-j)).flatMap (point N x):=by
      rw [←number,List.range_succ,List.flatMap_append]
      simp [List.append_assoc]
    exact ⟨c,bound,by simpa only [path,number,printed] using actual⟩
  obtain ⟨c,bound,actual⟩:=bounded_countdown 4 rowStep path N (512*(N+1)^2+2) counter descend
  refine ⟨c,by simpa only [show 1+(512*(N+1)^2+2)=512*(N+1)^2+3 by omega] using bound,?_⟩
  simpa [rowProgram,path,rowCode] using actual

def outerStep : Stmt Token 12 :=
  .seq (copyAdd 0 4 8) (.seq rowProgram (.seq (clear 2) (.seq (.inc 1) (.dec 3))))
def outerProgram : Stmt Token 12 := .loop 3 outerStep

theorem outer_step (N x remaining : ℕ) (out : List Token) (hx : x<N) :
    ∃c,c≤(512*(N+1)^2+3)*N+9*N+6 ∧
      Does outerStep (bank ⟨N,x,0,remaining+1,0⟩ 0 0 0 out) c
        (bank ⟨N,x+1,0,remaining,0⟩ 0 0 0 (out++rowCode N x)) := by
  let S:=bank ⟨N,x,0,remaining+1,0⟩ 0 0 0 out
  let A:=bank ⟨N,x,0,remaining+1,N⟩ 0 0 0 out
  have first:Does (copyAdd 0 4 8) S (7*N+2) A:=by
    convert copied S 0 4 8 (by decide) (by decide) (by decide) rfl using 1
    ext j
    · fin_cases j <;> simp [S,A,bank,Store.set,update]
    · rfl
  obtain ⟨c,bound,second⟩:=row_run N x (remaining+1) out hx
  let printed:=out++rowCode N x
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

theorem outer_run (N : ℕ) (out : List Token) :
    ∃c,c≤((512*(N+1)^2+3)*N+9*N+7)*N+1 ∧
      Does outerProgram (bank ⟨N,0,0,N,0⟩ 0 0 0 out) c
        (bank ⟨N,N,0,0,0⟩ 0 0 0 (out++graphCode N)) := by
  let path:=fun j=>bank ⟨N,N-j,0,j,0⟩ 0 0 0
    (out++(List.range (N-j)).flatMap (rowCode N))
  have counter:∀j,j≤N→(path j).reg 3=j:=by intro j _;simp [path,bank]
  have descend (j : ℕ) (live : j<N) :
      ∃c,c≤(512*(N+1)^2+3)*N+9*N+6 ∧ Does outerStep (path (j+1)) c (path j):=by
    obtain ⟨c,bound,actual⟩:=outer_step N (N-(j+1)) j
      (out++(List.range (N-(j+1))).flatMap (rowCode N)) (by omega)
    have number:N-(j+1)+1=N-j:=by omega
    have printed:(out++(List.range (N-(j+1))).flatMap (rowCode N))++rowCode N (N-(j+1))=
        out++(List.range (N-j)).flatMap (rowCode N):=by
      rw [←number,List.range_succ,List.flatMap_append]
      simp [List.append_assoc]
    exact ⟨c,bound,by simpa only [path,number,printed] using actual⟩
  obtain ⟨c,bound,actual⟩:=bounded_countdown 3 outerStep path N
    ((512*(N+1)^2+3)*N+9*N+6) counter descend
  refine ⟨c,by simpa only [show 1+((512*(N+1)^2+3)*N+9*N+6)=
    (512*(N+1)^2+3)*N+9*N+7 by omega] using bound,?_⟩
  simpa [outerProgram,path,graphCode] using actual

#print axioms row_run
#print axioms outer_run
end Paper7.DNNF.Explicit.CounterBank
