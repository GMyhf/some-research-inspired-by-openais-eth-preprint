import Paper7.CircuitOracleCompactRankTable

namespace Paper7.CircuitLanguages.Relativized.CompactRank
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter

def grid (n b : Term k):Grid k:=⟨b,n.plus (.constant 1),.constant 1,n.plus (.constant 1)⟩
def flagsFormula (f b n : Term k):Formula (k+3):=formula f.up.up.up b.up.up.up n.up.up.up (tick k) (column k)
def rows_ (f b n tmp : Term k):Family k:=(Cuboid.table (grid n b) (flagsFormula f b n)).compile tmp

theorem computed (f b n tmp : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (F : ℕ→Bool)
    (src:∀i<n.eval v,raw (f.eval v+i:ℕ)=F i)
    (low:f.eval v+n.eval v≤b.eval v) (space:b.eval v+(n.eval v+1)*(1*(n.eval v+1))≤tmp.eval v):
    agree (b.eval v+(n.eval v+1)*(1*(n.eval v+1)))
      (rows 0 raw ((rows_ f b n tmp).rows v)) (model raw (b.eval v) (n.eval v) F):=by
  apply Cuboid.memory (grid n b) (flagsFormula f b n) v tmp raw (model raw (b.eval v) (n.eval v) F) space (Cuboid.view_before raw (b.eval v) 1 (n.eval v+1) _)
  intro t ht h hh j hj
  have hz:h=0:=by change h<1 at hh;omega
  subst h
  let env_:=env v t 0 j
  have p:=result f.up.up.up b.up.up.up n.up.up.up (tick k) (column k) env_ raw F
  have tind:(tick k).eval env_=t:=(selections v t 0 j).1
  have jind:(column k).eval env_=j:=(selections v t 0 j).2.2
  dsimp only [env_] at p tind jind
  rw [raised,raised,raised,tind,jind] at p
  change t<n.eval v+1 at ht
  change j<n.eval v+1 at hj
  have q:=p low src (by omega) (by omega)
  change _ ∧ _=_
  refine ⟨q.1,?_⟩
  exact q.2.trans (Cuboid.view_cell raw (b.eval v) 1 (n.eval v+1) (fun r _ q=>decide (count F r=q)) t 0 j (by decide) hj).symm

end Paper7.CircuitLanguages.Relativized.CompactRank
#print axioms Paper7.CircuitLanguages.Relativized.CompactRank.computed

