import Paper7.QuantumCyclotomicHeight

/-! All twelve matrices in the source gate alphabet, with their actual
common denominators. The idle controlled-H block contains sqrt(2). -/
namespace Paper7.QuantumGates
open QuantumCyclotomic
inductive Single where | H | T | Tdg | S | Sdg | X | Z deriving DecidableEq
inductive Double where | CNOT | CZ | CS | SWAP | CH deriving DecidableEq
def phase (w:Word) (y x:Bool):Word:=if y=x then (if x then w else one) else zero
def single : Single→Bool→Bool→Word
  | .H,y,x=>if x && y then neg one else one
  | .T,y,x=>phase omega y x | .Tdg,y,x=>phase (conj omega) y x
  | .S,y,x=>phase phaseI y x | .Sdg,y,x=>phase (neg phaseI) y x
  | .X,y,x=>if y=(!x) then one else zero
  | .Z,y,x=>phase (neg one) y x
def identity (y x:Bool):Word:=if y=x then one else zero
def pair : Double→(Bool×Bool)→(Bool×Bool)→Word
  | .CNOT,(a,b),(c,d)=>if a=c ∧ b=(c^^d) then one else zero
  | .CZ,(a,b),(c,d)=>if a=c ∧ b=d then (if c && d then neg one else one) else zero
  | .CS,(a,b),(c,d)=>if a=c ∧ b=d then (if c && d then phaseI else one) else zero
  | .SWAP,(a,b),(c,d)=>if a=d ∧ b=c then one else zero
  | .CH,(a,b),(c,d)=>if a=c then (if c then single .H b d else if b=d then radical else zero) else zero
def k1 (g:Single):ℕ:=if g=.H then 1 else 0
def k2 (g:Double):ℕ:=if g=.CH then 1 else 0
noncomputable def scale:ℂ:=Real.sqrt 2
theorem scale_ne:scale≠0:=by unfold scale;exact_mod_cast (Real.sqrt_pos.mpr (by norm_num:(0:ℝ)<2)).ne'
noncomputable def diagonal (z:ℂ) (y x:Bool):ℂ:=if y=x then (if x then z else 1) else 0
noncomputable def oneGate : Single→Bool→Bool→ℂ
  | .H,y,x=>(if x && y then -1 else 1)/scale
  | .T,y,x=>diagonal (value omega) y x | .Tdg,y,x=>diagonal (star (value omega)) y x
  | .S,y,x=>diagonal Complex.I y x | .Sdg,y,x=>diagonal (-Complex.I) y x
  | .X,y,x=>if y=(!x) then 1 else 0
  | .Z,y,x=>diagonal (-1) y x
noncomputable def twoGate : Double→(Bool×Bool)→(Bool×Bool)→ℂ
  | .CNOT,(a,b),(c,d)=>if a=c ∧ b=(c^^d) then 1 else 0
  | .CZ,(a,b),(c,d)=>if a=c ∧ b=d then (if c && d then -1 else 1) else 0
  | .CS,(a,b),(c,d)=>if a=c ∧ b=d then (if c && d then Complex.I else 1) else 0
  | .SWAP,(a,b),(c,d)=>if a=d ∧ b=c then 1 else 0
  | .CH,(a,b),(c,d)=>if a=c then (if c then oneGate .H b d else if b=d then 1 else 0) else 0
theorem single_value (g:Single) (y x:Bool):value (single g y x)/scale^(k1 g)=oneGate g y x:=by
  cases g <;>cases x <;>cases y <;>simp [k1,single,oneGate,phase,diagonal]
theorem pair_value (g:Double) (y x:Bool×Bool):value (pair g y x)/scale^(k2 g)=twoGate g y x:=by
  rcases y with ⟨a,b⟩;rcases x with ⟨c,d⟩
  cases g <;>cases a <;>cases b <;>cases c <;>cases d <;>simp [k2,pair,twoGate,oneGate,single,←show (Real.sqrt 2:ℂ)=scale from rfl]
theorem single_height (g:Single) (y x:Bool):height (single g y x)≤1:=by
  cases g <;>cases y <;>cases x <;>decide
theorem pair_height (g:Double) (y x:Bool×Bool):height (pair g y x)≤2:=by
  rcases y with ⟨a,b⟩;rcases x with ⟨c,d⟩
  cases g <;>cases a <;>cases b <;>cases c <;>cases d <;>decide
#print axioms pair_value
#print axioms pair_height
end Paper7.QuantumGates
