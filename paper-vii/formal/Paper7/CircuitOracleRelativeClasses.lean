import Paper7.CircuitOraclePhysicalCall
import Paper7.CircuitOracleLanguage

/-! Weak and strong language time and the paired polynomial witness
definition with the project's actual finite oracle machines. All
machines in a statement query the same fixed set. -/
namespace Paper7.CircuitLanguages.Relativized.Complexity
open WordSimulation.MultiTape ReductionLanguages Filter

def Halts (A : Word→Bool) (M : Relativized.Machine q k) (T : ℕ→ℕ) :=
  ∀x,∃t≤T x.1,M.command (M.execute A 0 (M.initial x) t)=.halt
def Accept (A : Word→Bool) (M : Relativized.Machine q k) (x : Input):Prop:=
  ∃t,M.command (M.execute A 0 (M.initial x) t)=.halt ∧ M.readout (M.execute A 0 (M.initial x) t)=true
structure Verifier (A : Word→Bool) where
  q : ℕ
  k : ℕ
  device : Relativized.Machine q k
  coefficient : ℕ
  degree : ℕ
  halts : Halts A device (fun n=>coefficient*(n+1)^degree)

def NP (A : Word→Bool) (L : Language) := ∃V : Verifier A,∃c d : ℕ,∀x,L x↔
  ∃y : Fin (c*(x.1+1)^d)→Bool,Accept A V.device (pair x y)
def Weak (A : Word→Bool) (L : Language):=∃q k,∃M : Relativized.Machine q k,∃T,
  Relativized.DecidesWithin M A L T ∧ ReductionCalls.Subexponential T
def Strong (A : Word→Bool) (L : Language):=∀ε : ℝ,0<ε→∃q k,∃M : Relativized.Machine q k,∃T,∃C : ℝ,
  Relativized.DecidesWithin M A L T ∧ 1≤C ∧ ∀ᶠn : ℕ in atTop,(T n:ℝ)≤C*(2:ℝ)^((n:ℝ)^ε)
def W (A : Word→Bool):=∀L,NP A L→Weak A L
def U (A : Word→Bool):=∀L,NP A L→Strong A L

theorem stationary (M : Relativized.Machine q k) (A : Word→Bool) (S : Config q k 2)
    (halt : M.command S=.halt) (now t : ℕ):M.execute A now S t=S:=by
  induction t generalizing now with
  | zero=>rfl
  | succ t ih=>rw [Machine.execute,Machine.tick,halt];exact ih _
theorem terminal {M : Relativized.Machine q k} {A : Word→Bool} (x : Input) (t u : ℕ)
    (stop : M.command (M.execute A 0 (M.initial x) t)=.halt)
    (end_ : M.command (M.execute A 0 (M.initial x) u)=.halt):
    M.execute A 0 (M.initial x) t=M.execute A 0 (M.initial x) u:=by
  rcases Nat.le_total t u with le|le
  · have eq:u=t+(u-t):=by omega
    conv_rhs => rw [eq,Machine.execute_add,stationary _ _ _ stop]
  · have eq:t=u+(t-u):=by omega
    conv_lhs => rw [eq,Machine.execute_add,stationary _ _ _ end_]
theorem observed {A : Word→Bool} {M : Relativized.Machine q k} (x : Input) (t : ℕ)
    (stop : M.command (M.execute A 0 (M.initial x) t)=.halt):
    M.readout (M.execute A 0 (M.initial x) t)=true ↔ Accept A M x:=by
  constructor
  · exact fun yes=>⟨t,stop,yes⟩
  · rintro ⟨u,end_,yes⟩;rw [terminal x t u stop end_];exact yes
theorem accepted {A : Word→Bool} (V : Verifier A) (x : Input):
    ∃t≤V.coefficient*(x.1+1)^V.degree,let C:=V.device.execute A 0 (V.device.initial x) t
      V.device.command C=.halt ∧ (V.device.readout C=true↔Accept A V.device x):=by
  obtain ⟨t,ht,stop⟩:=V.halts x;exact ⟨t,ht,stop,observed x t stop⟩

end Paper7.CircuitLanguages.Relativized.Complexity
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.accepted
