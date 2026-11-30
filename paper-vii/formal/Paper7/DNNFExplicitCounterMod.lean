import Paper7.WordMultiTapeCounterPlacement

/-! A fixed five-counter modular-addition kernel. The modulus is data.
All copying, clearing, loop tests and unary head movements are paid. -/
namespace Paper7.DNNF.Explicit.Counter
open WordSimulation.MultiTape.CounterCode
open Stmt

def state (N u t : ℕ) (out : List Z) : Store Z 5 := ⟨![N,u,N-u,t,0],out⟩

def prepare : Stmt Z 5 := .seq (.dec 3) (.seq (.inc 1) (.dec 2))
def reset : Stmt Z 5 := .seq (clear 1) (copyAdd 0 2 4)
def increment : Stmt Z 5 := .seq prepare (.cond 2 reset .skip)
def modular : Stmt Z 5 := .loop 3 increment

theorem prepared (N u t : ℕ) (out : List Z) :
    Does prepare (state N u (t+1) out) 3 ⟨![N,u+1,N-(u+1),t,0],out⟩ := by
  let A:Store Z 5:=⟨![N,u,N-u,t,0],out⟩
  let B:Store Z 5:=⟨![N,u+1,N-u,t,0],out⟩
  have first:Does (.dec 3) (state N u (t+1) out) 1 A:=by
    convert Does.dec (state N u (t+1) out) 3 using 1
    ext j
    · fin_cases j <;> simp [A,state,update]
    · rfl
  have second:Does (.inc 1) A 1 B:=by
    convert Does.inc A 1 using 1
    ext j
    · fin_cases j <;> simp [A,B,update]
    · rfl
  have third:Does (.dec 2) B 1 ⟨![N,u+1,N-(u+1),t,0],out⟩:=by
    convert Does.dec B 2 using 1
    ext j
    · fin_cases j <;> simp [B,update]
      omega
    · rfl
  exact Does.seq first (Does.seq second third)

theorem reset_exact (N t : ℕ) (out : List Z) :
    Does reset (⟨![N,N,0,t,0],out⟩:Store Z 5) (9*N+3) (state N 0 t out) := by
  let S:Store Z 5:=⟨![N,N,0,t,0],out⟩
  let A:=S.set 1 0
  have first:Does (clear 1) S (2*N+1) A:=cleared S 1
  have second:=copied A 0 2 4 (by decide) (by decide) (by decide) (by simp [A,Store.set,update,S])
  have final:A.set 2 (A.reg 2+A.reg 0)=state N 0 t out:=by
    ext j
    · fin_cases j <;> simp [A,S,Store.set,update,state]
    · rfl
  have time:2*N+1+(7*A.reg 0+2)=9*N+3:=by simp [A,S,Store.set,update];omega
  simpa only [reset,final,time] using Does.seq first second

theorem increment_exact (N u t : ℕ) (out : List Z) (low : u<N) :
    ∃c,c≤9*N+7 ∧ Does increment (state N u (t+1) out) c (state N ((u+1)%N) t out) := by
  let S:Store Z 5:=⟨![N,u+1,N-(u+1),t,0],out⟩
  have first:Does prepare (state N u (t+1) out) 3 S:=prepared N u t out
  by_cases boundary:u+1=N
  · have same:S=⟨![N,N,0,t,0],out⟩:=by simp [S,boundary]
    have second:Does (.cond 2 reset .skip) S (1+(9*N+3)) (state N 0 t out):=by
      apply Does.yes
      · simp [S,boundary]
      · rw [same]
        exact reset_exact N t out
    refine ⟨9*N+7,le_rfl,?_⟩
    simpa only [increment,boundary,Nat.mod_self,show 3+(1+(9*N+3))=9*N+7 by omega]
      using Does.seq first second
  · have lt:u+1<N:=by omega
    have second:Does (.cond 2 reset .skip) S 2 S:=
      Does.no (by simpa [S] using (by omega : N-(u+1)≠0)) (Does.skip S)
    refine ⟨5,by omega,?_⟩
    have final:S=state N ((u+1)%N) t out:=by simp [S,state,Nat.mod_eq_of_lt lt]
    simpa only [increment,final] using Does.seq first second

theorem modular_exact (N u t : ℕ) (out : List Z) (low : u<N) :
    ∃c,c≤(9*N+8)*t+1 ∧ Does modular (state N u t out) c (state N ((u+t)%N) 0 out) := by
  have positive:0<N:=by omega
  let path:=fun j=>state N ((u+(t-j))%N) j out
  have counter:∀j,j≤t→(path j).reg 3=j:=by intro j _;simp [path,state]
  have descend (j : ℕ) (live : j<t) :
      ∃c,c≤9*N+7 ∧ Does increment (path (j+1)) c (path j):=by
    obtain ⟨c,bound,run⟩:=increment_exact N ((u+(t-(j+1)))%N) j out (Nat.mod_lt _ positive)
    have eq:(((u+(t-(j+1)))%N)+1)%N=(u+(t-j))%N:=by
      rw [Nat.mod_add_mod]
      congr 1
      omega
    exact ⟨c,bound,by simpa only [path,eq] using run⟩
  obtain ⟨c,bound,run⟩:=bounded_countdown 3 increment path t (9*N+7) counter descend
  refine ⟨c,by simpa only [show 1+(9*N+7)=9*N+8 by omega] using bound,?_⟩
  simpa only [modular,path,Nat.sub_self,Nat.add_zero,Nat.mod_eq_of_lt low,Nat.sub_zero] using run

#print axioms increment_exact
#print axioms modular_exact
end Paper7.DNNF.Explicit.Counter
