import Paper7.WordMultiTapeComposition
import Paper7.QuadraticVerifierPhysicalReplaySpace

/-! A permanent marker on every tape fixes the physical origin for
successive calls. After an erasing rightward sweep, all heads return
in parallel to this same marker, without reading or clearing any
part of the returned data word. -/
namespace Paper7.NativeDfsControl.Anchor
open WordSimulation.MultiTape
open QuadraticVerifier.RankReduction.Physical.Walsh.Replay

def action (pin:Fin B) (v:Query q k B→Bool):Action q k B:=
  ⟨v ∘ Sum.inl,fun i h=>v (.inr (i,h)),fun i=>if v (.inr (i,pin)) then 1 else 0⟩
def home (pin:Fin B):Machine q k B:=⟨Vector.ofFn (fun z=>let v:=decodeKey z
  if ∀i:Fin k,v (.inr (i,pin))=true then none else some (action pin v))⟩

def Anchored (pin:Fin B) (C:Config q k B):Prop:=∀i z,C.tape i z pin=decide (z=0)
def after (C:Config q k B) (u:ℕ):Config q k B:=
  {C with head:=fun i=>max 0 (C.head i-(u:ℤ))}

theorem fetched (pin:Fin B) (C:Config q k B):
    (home pin).table[code (read C)]=(if ∀i:Fin k,read C (.inr (i,pin))=true then none else some (action pin (read C))):=by
  change (Vector.ofFn _)[(code (read C)).val]=_;rw [Vector.getElem_ofFn,decode_code]

theorem test (pin:Fin B) (C:Config q k B) (mark:Anchored pin C):
    (∀i:Fin k,read C (.inr (i,pin))=true)↔∀i,C.head i=0:=by
  change (∀i,C.tape i (C.head i) pin=true)↔_
  constructor
  · intro h i;exact of_decide_eq_true ((mark i (C.head i)).symm.trans (h i))
  · intro h i;exact (mark i (C.head i)).trans (decide_eq_true (h i))

theorem next (pin:Fin B) (C:Config q k B) (mark:Anchored pin C) (u:ℕ):
    step (home pin) (after C u)=after C (u+1):=by
  let S:=after C u
  have tagged:Anchored pin S:=mark
  by_cases all_:∀i:Fin k,S.head i=0
  · have stop_:(home pin).table[code (read S)]=none:=by rw [fetched,if_pos ((test pin S tagged).mpr all_)]
    rw [show step (home pin) (after C u)=S from halted _ _ stop_]
    apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,rfl⟩
    funext i;have at_:=all_ i
    change max 0 (C.head i-(u:ℤ))=0 at at_
    change max 0 (C.head i-(u:ℤ))=max 0 (C.head i-((u+1:ℕ):ℤ));omega
  · have live:(home pin).table[code (read S)]=some (action pin (read S)):=by rw [fetched,if_neg (fun z=>all_ ((test pin S tagged).mp z))]
    change step (home pin) S=_
    unfold step result;rw [live,Option.getD_some]
    apply Config.mk.injEq .. |>.mpr
    refine ⟨rfl,?_,?_⟩
    · funext i
      change S.head i+displacement (if S.tape i (S.head i) pin then 1 else 0)=_
      rw [tagged];by_cases z:S.head i=0
      · rw [if_pos (decide_eq_true z)]
        change max 0 (C.head i-(u:ℤ))+0=max 0 (C.head i-((u+1:ℕ):ℤ))
        change max 0 (C.head i-(u:ℤ))=0 at z;omega
      · rw [if_neg (fun y=>z (of_decide_eq_true y))]
        change max 0 (C.head i-(u:ℤ))+(-1)=max 0 (C.head i-((u+1:ℕ):ℤ))
        change max 0 (C.head i-(u:ℤ))≠0 at z;omega
    · funext i z h
      change (if z=S.head i then S.tape i (S.head i) h else S.tape i z h)=_
      by_cases at_:z=S.head i
      · rw [if_pos at_,at_];rfl
      · rw [if_neg at_];rfl

theorem rewind (pin:Fin B) (C:Config q k B) (mark:Anchored pin C) (right:∀i,0≤C.head i) (u:ℕ):
    run (home pin) C u=after C u:=by
  induction u with
  | zero=>
    apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,rfl⟩
    funext i;change C.head i=max 0 (C.head i-((0:ℕ):ℤ));simp [right i]
  | succ u ih=>rw [run,ih];exact next pin C mark u

theorem finished (pin:Fin B) (C:Config q k B) (mark:Anchored pin C) (right:∀i,0≤C.head i)
    (R:ℕ) (width:∀i,C.head i≤(R:ℤ)):
    let S:=run (home pin) C R
    (home pin).table[code (read S)]=none ∧ S.head=(fun _=>0) ∧ S.tape=C.tape ∧
      Contained (home pin) C R R:=by
  have heads (i:Fin k):(after C R).head i=0:=by change max 0 (C.head i-(R:ℤ))=0;have:=width i;omega
  dsimp only;rw [rewind pin C mark right R]
  refine ⟨?_,funext heads,rfl,?_⟩
  · rw [fetched,if_pos ((test pin (after C R) mark).mpr heads)]
  · intro u _ i;rw [rewind pin C mark right u]
    change -(R:ℤ)≤max 0 (C.head i-(u:ℤ)) ∧ max 0 (C.head i-(u:ℤ))≤(R:ℤ)
    have:=width i;omega
end Paper7.NativeDfsControl.Anchor
#print axioms Paper7.NativeDfsControl.Anchor.finished
