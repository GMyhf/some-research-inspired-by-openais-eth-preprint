import Paper7.CircuitOracleEnumeration
import Paper7.CircuitLanguageFields
import Paper7.QuadraticVerifierPhysicalReplaySpace
import Mathlib.Data.Fintype.Pigeonhole

/-! The bounded-space triple for an ordinary deterministic multitape
machine. Space is the total number of cells in the visited intervals of
the writable tapes; their initial input uses the ordinary machine's own
two-track convention. Bits outside the windows are the unchanged input.
A repeated bounded configuration shortens a halting computation. -/
namespace Paper7.NativeValueOracle.BoundedSpace
open WordSimulation.MultiTape ReductionLanguages
open scoped BigOperators

abbrev Span (s:ℕ):=Fin (s+1)
structure Windows (k s:ℕ) where
  left:Fin k→Span s
  right:Fin k→Span s
  deriving DecidableEq, Fintype

def Windows.size (W:Windows k s):ℕ:=∑i,((W.left i).val+1+(W.right i).val)
def at_ (D:Decider) (x:Input) (t:ℕ):Config D.q D.k 2:=run D.machine (D.initial x) t

def Within (D:Decider) (x:Input) (s t:ℕ):Prop:=
  ∃W:Windows D.k s,W.size≤s ∧ ∀j:Fin (t+1),∀i,
    -((W.left i).val:ℤ)≤(at_ D x j.val).head i ∧ (at_ D x j.val).head i≤((W.right i).val:ℤ)
instance (D:Decider) (x:Input) (s t:ℕ):Decidable (Within D x s t):=by unfold Within;infer_instance

theorem earlier {D:Decider} {x:Input} {s t u:ℕ} (g:Within D x s t) (le:u≤t):Within D x s u:=by
  obtain ⟨W,size,span⟩:=g;exact ⟨W,size,fun j=>span ⟨j.val,by have:=j.isLt;omega⟩⟩

theorem in_range {D:Decider} {x:Input} {s t u:ℕ} (g:Within D x s t) (le:u≤t) (i:Fin D.k):
    -(s:ℤ)≤(at_ D x u).head i ∧ (at_ D x u).head i≤(s:ℤ):=by
  obtain ⟨W,_,span⟩:=g
  have obs:=span ⟨u,by omega⟩ i
  change -((W.left i).val:ℤ)≤(at_ D x u).head i ∧ (at_ D x u).head i≤((W.right i).val:ℤ) at obs
  have left:=(W.left i).isLt;have right:=(W.right i).isLt;omega

abbrev Pos (s:ℕ):=Fin (2*s+1)
abbrev Snapshot (D:Decider) (s:ℕ):= (Fin D.q→Bool)×(Fin D.k→Pos s)×(Fin D.k→Pos s→Fin 2→Bool)
def place (s:ℕ) (j:Pos s):ℤ:=(j.val:ℤ)-(s:ℤ)
def index_ (s:ℕ) (z:ℤ):Pos s:=⟨(z+(s:ℤ)).toNat%(2*s+1),Nat.mod_lt _ (by omega)⟩
theorem position {s:ℕ} {z:ℤ} (lo:-(s:ℤ)≤z) (hi:z≤(s:ℤ)):place s (index_ s z)=z:=by
  have noneg:0≤z+(s:ℤ):=by omega
  have low:((z+(s:ℤ)).toNat:ℤ)=z+s:=Int.toNat_of_nonneg noneg
  have fit:(z+(s:ℤ)).toNat<2*s+1:=by omega
  unfold place index_;simp only [Nat.mod_eq_of_lt fit];omega

def capture (D:Decider) (s:ℕ) (C:Config D.q D.k 2):Snapshot D s:=
  (C.register,fun i=>index_ s (C.head i),fun i j=>C.tape i (place s j))

theorem untouched {D:Decider} {x:Input} {s t:ℕ} (g:Within D x s t)
    (u:ℕ) (le:u≤t) (i:Fin D.k) (z:ℤ) (out:z< -(s:ℤ) ∨ (s:ℤ)<z) (b:Fin 2):
    (at_ D x u).tape i z b=(D.initial x).tape i z b:=by
  induction u with
  | zero=>rfl
  | succ u ih=>
    have lim:=in_range g (show u≤t by omega) i
    have ne:z≠(at_ D x u).head i:=by omega
    change (if z=(at_ D x u).head i then _ else (at_ D x u).tape i z b)=_
    rw [if_neg ne];exact ih (by omega)

theorem equal_configs {D:Decider} {x:Input} {s t i j:ℕ} (g:Within D x s t)
    (left:i≤t) (right:j≤t) (eq:capture D s (at_ D x i)=capture D s (at_ D x j)):at_ D x i=at_ D x j:=by
  have reg:=congrArg Prod.fst eq
  have head:(at_ D x i).head=(at_ D x j).head:=by
    funext p;have l:=in_range g left p;have r:=in_range g right p
    exact (position l.1 l.2).symm.trans ((congrArg (fun a:Snapshot D s=>place s (a.2.1 p)) eq).trans (position r.1 r.2))
  have cells:(at_ D x i).tape=(at_ D x j).tape:=by
    funext p z b
    by_cases loc:-(s:ℤ)≤z ∧ z≤(s:ℤ)
    · have atpos:=congrArg (fun a:Snapshot D s=>a.2.2 p (index_ s z) b) eq
      change (at_ D x i).tape p (place s (index_ s z)) b=(at_ D x j).tape p (place s (index_ s z)) b at atpos
      rwa [position loc.1 loc.2] at atpos
    · have outside:z< -(s:ℤ) ∨ (s:ℤ)<z:=by omega
      exact (untouched g i left p z outside b).trans (untouched g j right p z outside b).symm
  have regs:(at_ D x i).register=(at_ D x j).register:=reg
  have ext_ (a b:Config D.q D.k 2) (h:a.register=b.register) (p:a.head=b.head) (v:a.tape=b.tape):a=b:=by
    cases a;cases b;congr
  exact ext_ _ _ regs head cells

def Finishes (D:Decider) (x:Input) (s t:ℕ):Prop:=
    Within D x s t ∧ D.stopped (at_ D x t) ∧ (at_ D x t).register D.accept=true
instance (D:Decider) (x:Input) (s t:ℕ):Decidable (Finishes D x s t):=by
  let r:=D.machine.table[code (read (at_ D x t))]
  letI:Decidable (D.stopped (at_ D x t)):=decidable_of_iff (r.isNone=true) Option.isNone_iff_eq_none
  unfold Finishes;infer_instance

def Accepts (D:Decider) (x:Input) (s:ℕ):Prop:=∃t,Finishes D x s t
def cap (D:Decider) (s:ℕ):ℕ:=Fintype.card (Snapshot D s)
theorem cap_enough (D:Decider) (x:Input) (s:ℕ) (h:Accepts D x s):∃t≤cap D s,Finishes D x s t:=by
  let n:=Nat.find h
  have done_:Finishes D x s n:=Nat.find_spec h
  refine ⟨n,?_,done_⟩
  by_contra! exceeds
  have inj:Function.Injective (fun i:Fin (n+1)=>capture D s (at_ D x i.val)):=by
    intro i j same
    have impossible (u v:ℕ) (uv:u<v) (vn:v≤n) (eq:capture D s (at_ D x u)=capture D s (at_ D x v)):False:=by
      have configs:=equal_configs done_.1 (by omega) vn eq
      let k:=n-v
      have exact_:v+k=n:=by dsimp [k];omega
      have short:u+k<n:=by omega
      have tail_:at_ D x (u+k)=at_ D x n:=by
        change run D.machine (D.initial x) (u+k)=run D.machine (D.initial x) n
        rw [←exact_,ReductionLanguages.run_add,ReductionLanguages.run_add,show run D.machine (D.initial x) u=run D.machine (D.initial x) v from configs]
      have done_short:Finishes D x s (u+k):=⟨earlier done_.1 short.le,tail_ ▸ done_.2⟩
      exact (Nat.find_min h short) done_short
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · exact (impossible _ _ lt (by have:=j.isLt;omega) same).elim
    · exact Fin.ext eq
    · exact (impossible _ _ gt (by have:=i.isLt;omega) same.symm).elim
  have small:=Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at small
  change cap D s<n at exceeds
  change n+1≤cap D s at small
  omega

def decideTriple (D:Decider) (x:Input) (s:ℕ):Bool:=decide (∃i:Fin (cap D s+1),Finishes D x s i.val)
theorem decided (D:Decider) (x:Input) (s:ℕ):decideTriple D x s=true ↔ Accepts D x s:=by
  unfold decideTriple;rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i,h⟩;exact ⟨i.val,h⟩
  · intro yes;obtain ⟨t,room,stop⟩:=cap_enough D x s yes;exact ⟨⟨t,by omega⟩,stop⟩
end Paper7.NativeValueOracle.BoundedSpace
#print axioms Paper7.NativeValueOracle.BoundedSpace.cap_enough
#print axioms Paper7.NativeValueOracle.BoundedSpace.decided
