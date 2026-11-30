import Paper7.CircuitOracleRelativeRootClip
import Paper7.CircuitOracleRelativeGuardedAsk
import Paper7.CircuitOracleRelativeClasses
import Paper7.CircuitLanguageNormalizePair

namespace Paper7.CircuitLanguages.Relativized.Complexity.Hidden
open Preparation Counter ReductionLanguages

def normal (x : Input):=Fields.word (Normalizer.norm (Fields.bits x))
def normalized (M : Relativized.Machine q h):=Handoff.call (warm Normalizer.program) (port 1) M
def worker (k : ℕ):=(body k).guarded 6
def verifier (k : ℕ):=normalized (normalized (worker k))
def normalFee (n : ℕ):=6*n+11

theorem normal_length (x : Input):(normal x).1=2*x.1+1:=by
  change (Normalizer.norm (Fields.bits x)).length=_
  simp [Normalizer.norm,Fields.bits];omega
theorem normalization (M : Relativized.Machine q h) (A : Word→Bool) (x : Input) (u : ℕ)
    (stop:M.command (M.execute A 0 (M.initial (normal x)) u)=.halt):
    ∃t≤normalFee x.1+1+u,let R:=(normalized M).execute A 0 ((normalized M).initial x) t
      (normalized M).command R=.halt ∧ (normalized M).readout R=M.readout (M.execute A 0 (M.initial (normal x)) u):=by
  obtain ⟨s,path,bytes⟩:=Normalizer.printed x (fun _=>false)
  obtain ⟨v,hv,halt,head,data⟩:=warmed path
  rw [bytes] at hv data
  change v≤4*x.1+5+(normal x).1+4 at hv;rw [normal_length] at hv
  obtain ⟨t,ht,end_,eq⟩:=Handoff.called (warm Normalizer.program) (port 1) M A x (normal x) v u halt head data stop
  exact ⟨t,by unfold normalFee;omega,end_,eq⟩

def price (k n q y : ℕ):=normalFee n+1+(normalFee (2*n+1)+1+(fee k q y+3))
theorem session (k : ℕ) (A : Word→Bool) (x : Input) (q w tail : Word)
    (shape : normal (normal x)=src q (w++tail)) (width : w.length=Fields.root k q.length):
    ∃t≤price k x.1 q.length (w++tail).length,let M:=verifier k;let R:=M.execute A 0 (M.initial x) t
      M.command R=.halt ∧ M.readout R=(decide (tail.count true=0) && A (raw q w)):=by
  obtain ⟨s,path,file,err⟩:=scanned k q w tail A width
  obtain ⟨u,hu,stop,val⟩:=guarded_run path 6
  change (worker k).command ((worker k).execute A 0 ((worker k).initial (src q (w++tail))) u)=.halt at stop
  change (worker k).readout ((worker k).execute A 0 ((worker k).initial (src q (w++tail))) u)=_ at val
  rw [←shape] at stop val
  rw [file,err] at val
  obtain ⟨v,hv,done,answer⟩:=normalization (worker k) A (normal x) u stop
  obtain ⟨t,ht,last,known⟩:=normalization (normalized (worker k)) A x v done
  rw [normal_length] at hv
  exact ⟨t,by unfold price;omega,last,known.trans (answer.trans val)⟩

theorem typed (k : ℕ) (x : Input):∃q w tail : Word,normal (normal x)=src q (w++tail) ∧
    w.length=Fields.root k q.length ∧ q.length≤4*x.1+3 ∧ (w++tail).length≤4*x.1+3:=by
  obtain ⟨q,y,h⟩:=Normalizer.typed (Fields.bits x)
  let z:=Tagged.pairWord q y
  let rest:=y++List.replicate (z.length+1) false
  let r:=Fields.root k q.length
  have qz:q.length≤z.length:=by simp [z,Tagged.pairWord,Fields.unary]
  have room:r≤rest.length:=(RootMachine.at_most k q.length).trans (by simp [rest];omega)
  have raw:normal (normal x)=src q rest:=by
    change Fields.word (Normalizer.norm (Fields.bits (Fields.word (Normalizer.norm (Fields.bits x)))))=_
    rw [Fields.bits_word,h,Normalizer.pair];unfold src lead Tagged.pairWord
    simp only [List.append_assoc];rfl
  have sizes:2*q.length+1+rest.length=4*x.1+3:=by
    have eq:=congrArg Sigma.fst raw
    rw [normal_length,normal_length] at eq
    change _=(lead q++rest).length at eq
    simp only [lead,Fields.unary,List.length_append,List.length_replicate,List.length_singleton] at eq
    omega
  refine ⟨q,rest.take r,rest.drop r,?_,?_,by omega,?_⟩
  · rw [List.take_append_drop];exact raw
  · rw [List.length_take,Nat.min_eq_left room]
  · rw [List.take_append_drop];omega

theorem polynomial (k : ℕ):∃C d : ℕ,∀n q y,q≤4*n+3→y≤4*n+3→price k n q y≤C*(n+1)^d:=by
  let N:=fun n : ℕ=>4*n+3
  obtain ⟨a,e,limit⟩:=RootMachine.polynomial k
  let P:=fun n=>normalFee n+1+(normalFee (2*n+1)+1+(2+1+(2*N n+2)+1+(3*N n+1+1+(7*N n+2+a*(N n+1)^e))+1+N n+1+N n+3))
  have bound:PolyBound P:=by
    unfold P normalFee N
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,d,b⟩:=bound;refine ⟨C,d,?_⟩
  intro n q y small rest
  apply le_trans _ (b n)
  have root_:RootMachine.time q k≤a*(N n+1)^e:=(limit q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) _))
  unfold price fee P Padded.rootFee
  change q≤N n at small;change y≤N n at rest
  omega
end Paper7.CircuitLanguages.Relativized.Complexity.Hidden
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Hidden.session
#print axioms Paper7.CircuitLanguages.Relativized.Complexity.Hidden.polynomial

