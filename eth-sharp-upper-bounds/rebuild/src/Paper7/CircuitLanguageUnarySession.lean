import Paper7.CircuitLanguageUnaryClock
import Paper7.CircuitLanguageTaggedCheck
import Paper7.CircuitLanguageNormalizePair

/-! Compose the three ordinary, fixed machines on their real tapes.
The untrusted source certificate is interpreted in its original order.
Every invalid candidate goes through the bounded parser before rejection. -/
namespace Paper7.CircuitLanguages.Preparation.UnarySession
open Relativized Counter WordSimulation.MultiTape ReductionLanguages UnaryPreparation

def target (k c p : ℕ) (q y : Word) := let n := number k q
  Tagged.pairWord (Unary.source n) (WitnessSlice.digits y (count c p n))
def test (V : Verifier) (k c p : ℕ) (q y : Word) : Prop :=
  ShortSyntax.valid k q ∧ Accepts V.decider (Fields.word (target k c p q y))

def inner (V : Verifier) (k c p : ℕ) := call (warm (program k c p)) (port 10) (TaggedCallee.checked V.decider)
def limit (V : Verifier) (k c p N : ℕ) := let B := UnaryClock.bytes k c p N
  (UnaryClock.work k c p N+B+4)+1+(1+V.coefficient*(B+1)^V.degree)

theorem limit_poly (V : Verifier) (k c p : ℕ) : PolyBound (limit V k c p) := by
  obtain ⟨w,b,_⟩ := UnaryClock.polynomial k c p
  have one := PolyBound.constant 1
  exact (((w.add b).add (PolyBound.constant 4)).add one).add
    (one.add ((PolyBound.constant V.coefficient).mul ((b.add one).pow V.degree)))

theorem typed (V : Verifier) (k c p : ℕ) (q y : Word) (N : ℕ) (fit : q.length≤N) :
    let x := Fields.word (Tagged.pairWord q y)
    let M := inner V k c p
    ∃t≤limit V k c p N,let S := run M.machine (M.initial x) t
      M.stopped S ∧ (S.register M.accept=true ↔ test V k c p q y) := by
  let x := Fields.word (Tagged.pairWord q y)
  let w := target k c p q y
  let v := good k q
  let D := warm (program k c p)
  obtain ⟨s,path,word⟩ := compute k c p q y (fun _=>false)
  change s.word=v::w at word
  obtain ⟨t,work,ready,head,cells⟩ := warmed path
  rw [word] at work cells
  obtain ⟨u,clk,stop,result⟩ := accepts_clock V.decider _ V.halts (Fields.word w)
  obtain ⟨z,time,halt,val⟩ := TaggedCallee.answered V.decider v w u stop
  obtain ⟨j,fee,finish,ans⟩ := called D (port 10) (TaggedCallee.checked V.decider) x (v::w) t z ready head cells halt
  obtain ⟨decode,size,_⟩ := UnaryClock.budget k c p q y N fit
  change (v::w).length≤UnaryClock.bytes k c p N at size
  have len : (Fields.word w).1≤UnaryClock.bytes k c p N := by change w.length≤_;simp at size;omega
  have feeV : u≤V.coefficient*(UnaryClock.bytes k c p N+1)^V.degree := clk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) _))
  refine ⟨j,by dsimp only [limit];omega,finish,?_⟩
  apply (congrArg (fun b : Bool=>b=true) (ans.trans val)).to_iff.trans
  rw [Bool.and_eq_true]
  exact and_congr (valid k q) result

def machine (V : Verifier) (k c p : ℕ) := call (warm Normalizer.program) (port 1) (inner V k c p)

def total (V : Verifier) (k c p N : ℕ) := (4*N+5+(2*N+1)+4)+1+limit V k c p (2*N+1)

theorem total_poly (V : Verifier) (k c p : ℕ) : PolyBound (total V k c p) := by
  have n := PolyBound.identity
  have a := PolyBound.constant
  have z := ((a 2).mul n).add (a 1)
  exact ((((((a 4).mul n).add (a 5)).add z).add (a 4)).add (a 1)).add ((limit_poly V k c p).comp z)

set_option maxHeartbeats 900000 in
theorem ordinary (V : Verifier) (k c p : ℕ) (x : Input) (q y : Word)
    (asPair : Normalizer.norm (Fields.bits x)=Tagged.pairWord q y) :
    let M := machine V k c p
    ∃t≤total V k c p x.1,let S := run M.machine (M.initial x) t
      M.stopped S ∧ (S.register M.accept=true ↔ test V k c p q y) := by
  obtain ⟨s,path,printed⟩ := Normalizer.printed x (fun _=>false)
  obtain ⟨a,le,ready,head,cells⟩ := warmed path
  rw [printed,asPair] at cells
  have size : s.word.length=2*x.1+1 := by simp [printed,Normalizer.norm,Fields.bits];omega
  have eq := congrArg List.length asPair
  have fit : q.length≤2*x.1+1 := by simp [Normalizer.norm,Fields.bits,Tagged.pairWord,Fields.unary] at eq;omega
  obtain ⟨u,cost,stop,ok⟩ := typed V k c p q y (2*x.1+1) fit
  obtain ⟨t,work,done,answer⟩ := called (warm Normalizer.program) (port 1) (inner V k c p) x
    (Tagged.pairWord q y) a u ready head cells stop
  exact ⟨t,by change t≤(4*x.1+5+(2*x.1+1)+4)+1+_;omega,done,(congrArg (fun b : Bool=>b=true) answer).to_iff.trans ok⟩

theorem halts (V : Verifier) (k c p : ℕ) : HaltsWithin (machine V k c p) (total V k c p) := by
  intro x
  obtain ⟨q,y,eq⟩ := Normalizer.typed (Fields.bits x)
  obtain ⟨t,bound,stop,_⟩ := ordinary V k c p x q y eq
  exact ⟨t,bound,stop⟩

end Paper7.CircuitLanguages.Preparation.UnarySession
#print axioms Paper7.CircuitLanguages.Preparation.UnarySession.ordinary
#print axioms Paper7.CircuitLanguages.Preparation.UnarySession.halts
