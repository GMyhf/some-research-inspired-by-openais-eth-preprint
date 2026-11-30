import Paper7.CircuitLanguageCapClock

/-! Render the self-delimiting first word of the original verifier pair
and compute its exact prescribed witness length c(n+1)^p from the
decoded unary input length. The witness region itself remains unread. -/
namespace Paper7.CircuitLanguages.Preparation.WitnessLength
open Relativized Counter WordSimulation.MultiTape.CounterCode WordSimulation.MultiTape.CounterCode.Stmt
abbrev Tape := Store Bool 10

def clean (d e credit n amount : ℕ) (out : Word) : Tape := ⟨fun i =>
  if i=0 then d else if i=1 then amount else if i=3 then e else if i=4 then credit else if i=5 then n else 0,out⟩

def first : Stmt Bool 10 := .seq (emitKept 5 1 7 true) (.seq (.emit false) (emitKept 5 1 7 true))
def pairHead (n : ℕ) := Fields.unary n++List.replicate n true

theorem prefixed (d e credit n : ℕ) (out : Word) :
    Does first (clean d e credit n 0 out) (20*n+7) (clean d e credit n 0 (out++pairHead n)) := by
  let s := clean d e credit n 0 out
  let a : Tape := {s with out:=s.out++List.replicate n true}
  let b : Tape := {a with out:=a.out++[false]}
  have W : Does (emitKept 5 1 7 true) s (10*n+3) a := kept s _ _ _ _ (by decide) (by decide) (by decide) rfl rfl
  have V : Does (.emit false) a 1 b := Does.emit .. 
  have E := kept b (5:Fin 10) 1 7 true (by decide) (by decide) (by decide) rfl rfl
  have terminal : ({b with out:=b.out++List.replicate (b.reg 5) true}:Tape)=clean d e credit n 0 (out++pairHead n) := by
    apply Store.extensional
    · exact fun _=>rfl
    · simp [a,b,s,clean,pairHead,Fields.unary,List.append_assoc]
  rw [terminal] at E
  have fee : 10*n+3+(1+(10*b.reg 5+3))=20*n+7 := by change 10*n+3+(1+(10*n+3))=20*n+7;omega
  simpa only [first,fee] using Does.seq W (Does.seq V E)

def seed : Stmt Bool 10 := .seq (clear 0) (.seq (copyAdd 5 0 7) (.seq (.inc 0) (.inc 6)))
def seedCost (d n : ℕ) := 2*d+1+(7*n+2+(1+1))

theorem seeded (d err rem n : ℕ) (w : Word) :
    Does seed (clean d err rem n 0 w) (seedCost d n)
      (PowerCounter.frame (clean (n+1) err rem n 0 w) (n+1) 1 0) := by
  let s := clean d err rem n 0 w
  let a := s.set 0 0
  let b := a.set 0 (a.reg 0+a.reg 5)
  let t := b.set 0 (b.reg 0+1)
  have Z := cleared s (0:Fin 10)
  have C : Does (copyAdd 5 0 7) a (7*n+2) b := copied a _ _ _ (by decide) (by decide) (by decide) rfl
  have I : Does (.inc 0) b 1 t := Does.inc ..
  have J : Does (.inc 6) t 1 (t.set 6 (t.reg 6+1)) := Does.inc ..
  have end_ : t.set 6 (t.reg 6+1)=PowerCounter.frame (clean (n+1) err rem n 0 w) (n+1) 1 0 := by
    apply Store.extensional
    · intro i;fin_cases i <;> simp +decide [s,a,b,t,clean,PowerCounter.frame,Store.set,update]
    · rfl
  rw [end_] at J
  exact Does.seq Z (Does.seq C (Does.seq I J))

def repeated : ℕ→Stmt Bool 10
  | 0 => .skip
  | c+1 => .seq (repeated c) (copyAdd 6 1 7)

theorem repeated_exact (s : Tape) (c : ℕ) (zero : s.reg 7=0) :
    Does (repeated c) s (1+c*(7*s.reg 6+2)) (s.set 1 (s.reg 1+c*s.reg 6)) := by
  induction c with
  | zero => simpa [repeated,set_self] using Does.skip s
  | succ c ih =>
    let a := s.set 1 (s.reg 1+c*s.reg 6)
    have eq (j : Fin 10) (other : j≠1) : a.reg j=s.reg j := by simp [a,Store.set,update,other]
    have C := copied a (6:Fin 10) 1 7 (by decide) (by decide) (by decide) ((eq 7 (by decide)).trans zero)
    have last : a.set 1 (a.reg 1+a.reg 6)=s.set 1 (s.reg 1+(c+1)*s.reg 6) := by
      apply Store.extensional
      · intro i;by_cases h : i=1 <;> simp +decide [h,a,Store.set,update,Nat.succ_mul,Nat.add_assoc]
      · rfl
    rw [last] at C
    simpa only [repeated,eq 6 (by decide),Nat.succ_mul,Nat.add_assoc] using Does.seq ih C

def lengthCode (c p : ℕ) : Stmt Bool 10 := .seq seed (.seq (PowerCounter.raised p) (repeated c))
def time (d n c p : ℕ) := seedCost d n+(PowerCounter.clock (n+1) p+(1+c*(7*(n+1)^p+2)))

theorem calculated (d e rem n c p : ℕ) (out : Word) :
    ∃t : Tape,Does (lengthCode c p) (clean d e rem n 0 out) (time d n c p) t ∧ t.out=out ∧
      t.reg 1=c*(n+1)^p ∧ t.reg 3=e := by
  let s := clean (n+1) e rem n 0 out
  let v := (n+1)^p
  let z := PowerCounter.frame s (n+1) v 0
  have F := seeded d e rem n out
  have P := PowerCounter.powered s (n+1) p
  have C := repeated_exact z c rfl
  refine ⟨_,Does.seq F (Does.seq P C),rfl,?_,rfl⟩
  simp +decide [z,s,v,PowerCounter.frame,clean,Store.set,update]

end Paper7.CircuitLanguages.Preparation.WitnessLength
#print axioms Paper7.CircuitLanguages.Preparation.WitnessLength.prefixed
#print axioms Paper7.CircuitLanguages.Preparation.WitnessLength.calculated
