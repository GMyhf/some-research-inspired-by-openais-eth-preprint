import ChronologyPhysical
import ExactAllRows

noncomputable section
namespace Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open NativeDfsControl.Files NativeDfsActive.Direct NativeValueOracle
open DefinitionalCNF PermissionDiagonalOrder
open Paper7.DiagonalCompose.GeometryRootABI

structure CycleWire where
  q : SignedThree
  e : Nat
  outside : 2*total q.cnf ≤ e
  bound : e < 2*total q.cnf+4*(q.n+total q.cnf)

def wire (a : CycleWire) : Word := pair a.q.toSigned.raw (tally a.e)
def rel (a : CycleWire) := a.e-2*total a.q.cnf
def ordinal (a : CycleWire) : Nat := rel a/4
def clone (a : CycleWire) : CloneRequest := ⟨a.q,⟨ordinal a,by
  have hb:=a.bound
  have hl:=a.outside
  unfold ordinal rel
  omega⟩⟩

def cycleLeft (a : CycleWire) : Nat :=
  if rel a%2=0 then
    if (rel a/2)%2=0 then ordinal a else next (clone a)
  else a.q.n+total a.q.cnf+a.q.cnf.length+ordinal a

def cycleX (a : CycleWire) : Bool := decide ((rel a/2)%2=1 ∧ rel a%2=1)

theorem parity {A : Type} (src : A → Word) (f : A → Nat)
    (p : Prints src (fun a=>tally (f a))) :
    Prints src (fun a=>tally (f a%2)) := by
  have half := NativePublicNumbers.quotient_from src f (fun _=>2) (fun _=>show 0<(2:Nat) by decide) p (constant src (tally 2))
  have two := NativePublicNumbers.scale src 2 (fun a=>f a/2) half
  apply (NativePublicNumbers.sub src _ _ p two).congr
  intro a
  have hx := Nat.mod_add_div (f a) 2
  congr 1
  change f a-2*(f a/2)=f a%2
  omega

theorem empty_cases {A : Type} {src : A → Word} {f : A → Nat}
    (p : Prints src (fun a=>tally (f a)))
    {left right : A → Word} (L : Prints src left) (R : Prints src right) :
    Prints src (fun a=>if f a=0 then left a else right a) := by
  simpa only [tally,List.length_replicate] using p.ifEmpty L R

theorem actual_cycle_fields :
    Prints wire (fun a=>tally (cycleLeft a)) ∧ Prints wire (fun a=>[cycleX a]) := by
  have q : Prints wire (fun a=>a.q.toSigned.raw) := (copy wire).first
  have en : Prints wire (fun a=>tally a.e) := (copy wire).second
  have n : Prints wire (fun a=>tally a.q.n) := q.then_ ((measureField 0).reindex (fun a : CycleWire=>a.q.toSigned))
  have m : Prints wire (fun a=>tally a.q.cnf.length) := q.then_ ((measureField 1).reindex (fun a : CycleWire=>a.q.toSigned))
  have h : Prints wire (fun a=>tally (total a.q.cnf)) := q.then_ ((measureField 2).reindex (fun a : CycleWire=>a.q.toSigned))
  have base := NativePublicNumbers.scale wire 2 (fun a=>total a.q.cnf) h
  have r : Prints wire (fun a=>tally (rel a)) := NativePublicNumbers.sub wire _ _ en base
  have i : Prints wire (fun a=>tally (ordinal a)) :=
    NativePublicNumbers.quotient_from wire rel (fun _=>4) (fun _=>show 0<(4:Nat) by decide) r (constant wire (tally 4))
  have rh : Prints wire (fun a=>tally (rel a/2)) :=
    NativePublicNumbers.quotient_from wire rel (fun _=>2) (fun _=>show 0<(2:Nat) by decide) r (constant wire (tally 2))
  have j := parity wire _ rh
  have b := parity wire _ r
  have nxt : Prints wire (fun a=>tally (next (clone a))) :=
    (q.both i).then_ (successor.reindex clone)
  constructor
  · apply (empty_cases b (empty_cases j i nxt) (((n.tallyAdd h).tallyAdd m).tallyAdd i)).congr
    intro a
    by_cases hz : rel a%2=0
    · by_cases ht : (rel a/2)%2=0 <;> simp [cycleLeft,hz,ht]
    · simp [cycleLeft,hz]
  · apply (empty_cases b (constant wire [false])
      (empty_cases j (constant wire [false]) (constant wire [true]))).congr
    intro a
    have hh:=Nat.mod_lt (rel a / 2) (by decide : 0<2)
    have hr:=Nat.mod_lt (rel a) (by decide : 0<2)
    by_cases p : rel a%2=0
    · simp [cycleX,p]
    · by_cases q : (rel a/2)%2=0
      · simp [cycleX,p,q]
      · have hp : rel a%2=1 := by omega
        have hq : (rel a/2)%2=1 := by omega
        simp [cycleX,hp,hq]

#print axioms actual_cycle_fields
end Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical