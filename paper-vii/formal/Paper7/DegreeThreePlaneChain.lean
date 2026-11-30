import Paper7.DegreeThreeCrossFive

/-! Arbitrarily many geometrically ordered transverse crossings on one
line have just one transported bit. The end-to-end exclusive-or is
preserved also when the line crosses no previous directed arc. -/
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Passage
open Series
variable {k:ℕ}
def beforeBit (top:Bool) (up:Fin k→Bool):Fin (k+1)→Bool:=Fin.cases top (fun i=> !(up i))
def afterBit (bottom:Bool) (up:Fin k→Bool):Fin (k+1)→Bool:=Fin.lastCases bottom up
def valid (a b:Bool) (up:Fin k→Bool):Prop:=∀j,beforeBit a up j≠afterBit b up j

theorem constant (a b:Bool) (up:Fin k→Bool):valid a b up ↔ b=(!a) ∧ up=(fun _=> !a):=by
  cases k with
  | zero=>
    constructor
    · intro h;exact ⟨(Five.opposite ..).mp (h 0),Subsingleton.elim ..⟩
    · rintro ⟨end_,_⟩ j;have j0:j=0:=@Subsingleton.elim (Fin 1) _ _ _;subst j
      exact (Five.opposite ..).mpr end_
  | succ k=>
    constructor
    · intro h
      have first:a≠up 0:=by
        have hi:=h ((0:Fin (k+1)).castSucc)
        change a≠Fin.lastCases (motive:=fun _=>Bool) b up (0:Fin (k+1)).castSucc at hi
        rwa [Fin.lastCases_castSucc] at hi
      have adjacent (j:Fin k):up j.succ=up j.castSucc:=by
        have hi:=h j.succ.castSucc
        change Fin.cases (motive:=fun _=>Bool) a (fun x=> !(up x)) (j.castSucc.succ)≠Fin.lastCases (motive:=fun _=>Bool) b up j.succ.castSucc at hi
        rw [Fin.cases_succ,Fin.lastCases_castSucc] at hi
        have folded:=(Five.opposite ..).mp hi;simpa only [Bool.not_not] using folded
      have all_ (i:Fin (k+1)):up i=(!a):=
        Fin.induction ((Five.opposite ..).mp first) (fun j old=>(adjacent j).trans old) i
      have last:=h (Fin.last (k+1))
      change Fin.cases (motive:=fun _=>Bool) a (fun x=> !(up x)) (Fin.last k).succ≠Fin.lastCases (motive:=fun _=>Bool) b up (Fin.last (k+1)) at last
      rw [Fin.cases_succ,Fin.lastCases_last,all_,Bool.not_not] at last
      exact ⟨(Five.opposite ..).mp last,funext all_⟩
    · rintro ⟨rfl,rfl⟩ j
      have be:beforeBit a (fun _:Fin (k+1)=> !a) j=a:=by
        refine Fin.cases rfl (fun v=>?_) j
        change (!(!a))=a;exact Bool.not_not a
      have af:afterBit (!a) (fun _:Fin (k+1)=> !a) j=(!a):=by
        refine Fin.lastCases ?_ (fun v=>?_) j
        · exact Fin.lastCases_last ..
        · exact Fin.lastCases_castSucc ..
      change beforeBit a _ j ≠ afterBit (!a) _ j;rw [be,af]
      cases a <;>decide
end Paper7.DegreeThreeHamiltonian.PlaneCross.Passage
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Passage.constant
