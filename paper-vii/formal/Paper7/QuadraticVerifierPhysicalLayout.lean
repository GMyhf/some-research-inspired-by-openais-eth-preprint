import Paper7.QuadraticVerifierPhysicalTrace

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree

def area (n s : ℕ):=(s+1)*(s+1)*polyCells n
def stride (n s : ℕ):=area n s+s+2
def input (n s p : ℕ):=p*stride n s
def gaussian (n s p : ℕ):=input n s p+s*polyCells n
def flags (n s p : ℕ):=input n s p+area n s
def result (n s p d : ℕ):=gaussian n s p+s*(s*polyCells d)

def areaT (N S : Term k):=((S.plus (.constant 1)).times (S.plus (.constant 1))).times (widthT N)
def strideT (N S : Term k):=((areaT N S).plus S).plus (.constant 2)
def inputT (N S p : Term k):=p.times (strideT N S)
def gaussT (N S p : Term k):=(inputT N S p).plus (S.times (widthT N))
def flagsT (N S p : Term k):=(inputT N S p).plus (areaT N S)
def nextT (N S p : Term k):=inputT N S (p.plus (.constant 1))

theorem input_eq (N S p : Term k) (v : Fin k→ℕ):(inputT N S p).eval v=input (N.eval v) (S.eval v) (p.eval v):=by
  simp only [inputT,input,strideT,stride,areaT,area,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]
theorem gauss_eq (N S p : Term k) (v : Fin k→ℕ):(gaussT N S p).eval v=gaussian (N.eval v) (S.eval v) (p.eval v):=by
  simp only [gaussT,gaussian,input_eq,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]
theorem flags_eq (N S p : Term k) (v : Fin k→ℕ):(flagsT N S p).eval v=flags (N.eval v) (S.eval v) (p.eval v):=by
  simp only [flagsT,flags,input_eq,areaT,area,Term.plus,Term.eval,Bin.eval,Term.times_value,width_value]
theorem next_eq (N S p : Term k) (v : Fin k→ℕ):(nextT N S p).eval v=input (N.eval v) (S.eval v) (p.eval v+1):=by
  simp only [nextT,input_eq,Term.plus,Term.eval,Bin.eval]
theorem monotone {d n : ℕ} (h:d≤n):polyCells d≤polyCells n:=by unfold polyCells;gcongr
theorem before (n s p d : ℕ) (h:d≤n):input n s p+s*polyCells d≤gaussian n s p:=Nat.add_le_add_left (Nat.mul_le_mul_left _ (monotone h)) _
theorem enough (n s p d : ℕ) (h:d≤n):gaussian n s p+(s+1)*(s*polyCells d)≤flags n s p:=by
  have bound:=Nat.mul_le_mul_left (s+1) (Nat.mul_le_mul_left s (monotone h))
  have room:s*polyCells n+(s+1)*(s*polyCells n)≤area n s:=by unfold area;ring_nf;omega
  unfold gaussian flags;omega
theorem output (n s p : ℕ):flags n s p+s+2=input n s (p+1):=by unfold flags input stride;rw [Nat.succ_mul];omega
theorem start_le (n s p : ℕ):input n s p ≤ input n s (p+1):=by unfold input;rw [Nat.succ_mul];omega
theorem result_lt (n s p d i j : ℕ) (dim:d≤n) (hi:i<s) (hj:j<polyCells d):
    result n s p d+i*polyCells d+j < input n s (p+1):=by
  have room:=Cuboid.level_end (gaussian n s p) s (polyCells d) s i j hi hj
  have cap:=enough n s p d dim
  have tail:=output n s p
  unfold Cuboid.index at room;unfold result;omega

def step (N S p : Term k):Family k:=
  phase (N.minus (p.plus (.constant 1))) S (inputT N S p) (gaussT N S p) (flagsT N S p) (nextT N S p)
def endStage (N S : Term k):Family k:=closePhase (.constant 0) S (inputT N S N) (gaussT N S N) (flagsT N S N)

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.enough

