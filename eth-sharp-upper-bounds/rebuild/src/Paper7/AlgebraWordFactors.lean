import Paper7.AlgebraWordRestriction

/-! The selected independent permissions themselves carry the signs.
All remaining physical inputs are constant. At every coordinate each
actual product of owner-local group functions separates on one split. -/

namespace Paper7.WordRestriction
open Finset SixSwitch HeavyWords
open scoped Classical BigOperators
variable {N k K u:ℕ} {A F:Type} [DecidableEq A] [CommMonoid F] (s:Source N k K u A)

def pin (p:Fin k×Bool):CopyCuts.Port N K:=(s.live p,s.representative (s.live p))

omit [DecidableEq A] in
theorem pair_enabled (sign:Fin k→Bool→Bool) (b:Fin k) (β:Bool) :
    enabled (ring s.fit s.labels) sign (s.live (b,β)).val.1 (s.live (b,β)).val.2 ↔ sign b β=true:=by
  let S:=ring s.fit s.labels
  rw [s.location]
  change enabled S sign (v S b (tail β).castSucc) (v S b (head β)) ↔ _
  constructor
  · exact fun h=>h.2 b β rfl rfl
  · intro ok
    have e:= (chosen S (fun _=>β) b β).mpr rfl
    refine ⟨e ▸ permitted S (fun _=>β) (v S b (tail β).castSucc),?_⟩
    intro c γ eq _
    have same:=S.port.injective eq
    have bc:b=c:=congrArg (fun p:Fin k×Fin 6=>p.1) same
    have bg:β=γ:=(by decide:Function.Injective fun (b:Bool)=>(tail b).castSucc) (congrArg (fun p:Fin k×Fin 6=>p.2) same)
    exact (bc ▸ bg ▸ ok)

omit [DecidableEq A] in
theorem live_value (sign:Fin k→Bool→Bool) (b:Fin k) (β:Bool):
    assignment s sign (pin s (b,β))=sign b β:=by
  simp only [assignment,pin,if_true]
  exact ((decide_eq_decide.mpr (pair_enabled s sign b β)).trans (Bool.decide_eq_true))

omit [DecidableEq A] in
theorem frozen (left right:Fin k→Bool→Bool) (p:CopyCuts.Port N K)
    (absent:∀a,p≠pin s a):assignment s left p=assignment s right p:=by
  unfold assignment
  split
  · next rc=>
    have no (a:Fin k×Bool):¬(p.1.val.1=v (ring s.fit s.labels) a.1 (tail a.2).castSucc ∧
          p.1.val.2=v (ring s.fit s.labels) a.1 (head a.2)):=by
      rintro ⟨l,h⟩
      have e:p.1=s.live a:=Subtype.ext ((Prod.ext l h).trans (s.location a.1 a.2).symm)
      exact absent a (Prod.ext e (rc.trans (congrArg s.representative e)))
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> exact ⟨h.1,fun b β l r=>(no (b,β) ⟨l,r⟩).elim⟩
  · rfl

variable (word:CopyCuts.Port N K→Word u A) (owner:∀p,word (pin s p)=s.words p.2)
def signs (x y:Fin k→Bool) (b:Fin k) (β:Bool):Bool:=if β then y b else x b
noncomputable def groupAt (i:Fin (u+1)) (a:A) (x y:Fin k→Bool) (p:{p:CopyCuts.Port N K // word p i=a}):Bool:=
  assignment s (signs x y) p.val

include owner in
omit [DecidableEq A] in
theorem local_change (i:Fin (u+1)) (a:A) (x y x' y':Fin k→Bool)
    (row:a=s.words false i → x=x') (col:a=s.words true i → y=y') :
    groupAt s word i a x y=groupAt s word i a x' y':=by
  funext p
  by_cases active:∃v,p.val=pin s v
  · obtain ⟨⟨b,β⟩,e⟩:=active
    have own:a=s.words β i:=p.property.symm.trans (congrFun ((congrArg word e).trans (owner (b,β))) i)
    unfold groupAt
    rw [e,live_value,live_value]
    cases β
    · simp only [signs,Bool.false_eq_true,if_false];exact congrFun (row own) b
    · simp only [signs,if_true];exact congrFun (col own) b
  · exact frozen s _ _ p.val (fun a e=>active ⟨a,e⟩)

include owner in
theorem product [Fintype A] (i:Fin (u+1)) (family:(a:A)→({p:CopyCuts.Port N K // word p i=a}→Bool)→F):
    ∃U V:(Fin k→Bool)→F,∀x y,(∏a,family a (groupAt s word i a x y))=U x*V y:=by
  let r:=s.words false i
  let zero:Fin k→Bool:=fun _=>false
  refine ⟨fun x=>family r (groupAt s word i r x zero),fun y=>∏a∈(univ.erase r),family a (groupAt s word i a zero y),?_⟩
  intro x y;rw [←mul_prod_erase (f:=fun a=>family a (groupAt s word i a x y)) univ (mem_univ r)]
  apply congrArg₂ (·*·)
  · apply congrArg (family r)
    exact local_change s word owner _ _ _ _ _ _ (fun _=>rfl) (fun eq=>(s.separated i eq).elim)
  · apply prod_congr rfl;intro a ha;apply congrArg (family a)
    exact local_change s word owner _ _ _ _ _ _ (fun eq=>((mem_erase.mp ha).1 eq).elim) (fun _=>rfl)

#print axioms pair_enabled
#print axioms live_value
#print axioms frozen
#print axioms local_change
#print axioms product
end Paper7.WordRestriction
