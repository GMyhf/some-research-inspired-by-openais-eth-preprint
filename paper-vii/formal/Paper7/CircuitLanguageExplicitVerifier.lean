import Paper7.CircuitLanguageExplicitShape
import Paper7.CircuitLanguageExplicitSearch
import Paper7.CircuitLanguageShortWitness

/-! A single fixed two-track ordinary machine verifies the actual C1
circuit and its original assignment. Exact-length mode has precisely
the source relation. The count verifier requires all surplus bits zero. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open ReductionLanguages CircuitEncoding NativeBinary ResidueSegments

def checker (mode : Bool):=FamilyDecision.decider (verifierProgram mode)
theorem clock (mode : Bool):∃C d,DecidesWithin (checker mode) (fun z=>FamilyDecision.answer (verifierProgram mode) z=true)
    (fun n=>C*(n+1)^d):=FamilyDecision.actual _

theorem observed (mode : Bool) (z : Input):Accepts (checker mode) z↔FamilyDecision.answer (verifierProgram mode) z=true:=by
  obtain ⟨_,_,run_⟩:=clock mode
  obtain ⟨t,_,stopped,correct⟩:=run_ z
  constructor
  · rintro ⟨u,halt,yes⟩;apply correct.mp
    rw [terminal_equal (checker mode) _ t u stopped halt];exact yes
  · intro yes;exact ⟨t,stopped,correct.mpr yes⟩

theorem raw_pair (mode : Bool) (q : List Bool) (y : Fin W→Bool):
    let xs:=List.ofFn y
    let N:=(bytes q xs).length
    Accepts (checker mode) (pair (Fields.word q) y) ↔ ∃s,Fit mode s N ∧ accepted s N (tape q xs):=by
  rw [observed,search_answer]
  have bits : Fields.bits (pair (Fields.word q) y)=bytes q (List.ofFn y):=by
    rw [ShortWitness.original_pair,Fields.bits_word];rfl
  have len:(pair (Fields.word q) y).1=(bytes q (List.ofFn y)).length:=by rw [←bits];exact List.length_ofFn.symm
  rw [bits,len];rfl

theorem canonical_pair (mode : Bool) (C : Circuit (Fin w)) (y : Fin W→Bool):
    Accepts (checker mode) (pair (Fields.word (word C)) y) ↔ ∃h:w≤W,
      (mode=true→w=W) ∧ (∀j : Fin W,w≤j.val→y j=false) ∧ C.eval (fun j=>y (Fin.castLE h j))=true:=by
  let s:=shape C
  let l:=layout s
  let xs:=List.ofFn y
  let m:=tape (word C) xs
  let N:=(bytes (word C) xs).length
  have len:N=l.assignment+W:=by rw [show N=l.assignment+xs.length from packet_length C xs];exact congrArg (l.assignment+·) List.length_ofFn
  have data_ : ∀j : Fin W,m (l.assignment+j.val:ℕ)=y j:=by
    apply view_field
    have loaded: view m l.assignment xs.length=xs:=(fields C xs).2.2.2.2.2.2.2
    simpa only [xs,List.length_ofFn] using loaded
  have size_ (fit:Fit mode s N) : w≤W ∧ (mode=true→w=W):=by
    cases mode with
    | false=>change l.assignment+w≤N at fit;exact ⟨by omega,fun impossible=>by contradiction⟩
    | true=>change l.assignment+w=N at fit;exact ⟨by omega,fun _=>by omega⟩
  have cap (h:w≤W) (same:mode=true→w=W):Fit mode s N:=by
    cases mode with
    | false=>change l.assignment+w≤N;omega
    | true=>change l.assignment+w=N;have:=same rfl;omega
  have copy (h:w≤W):ResidueSlices.rawBits m l.assignment w=(fun j=>y (Fin.castLE h j)):=by
    funext j;exact data_ (Fin.castLE h j)
  have tail (h:w≤W): (∀i<xs.length-w,m (l.assignment+w+i:ℕ)=false) ↔ ∀j : Fin W,w≤j.val→y j=false:=by
    have n:xs.length=W:=List.length_ofFn
    constructor
    · intro z j hi;have small:j.val-w<xs.length-w:=by have:=j.isLt;omega
      have eq:=z (j.val-w) small
      rw [show l.assignment+w+(j.val-w)=l.assignment+j.val by omega,data_ j] at eq
      exact eq
    · intro z i hi;let j:Fin W:=⟨w+i,by omega⟩
      have eq:l.assignment+w+i=l.assignment+j.val:=by dsimp [j];omega
      rw [eq,data_ j];exact z j (by dsimp [j];omega)
  apply (raw_pair mode (word C) y).trans
  constructor
  · rintro ⟨s',fit,yes⟩
    have eq:=only_shape C xs s' N yes
    change s'=s at eq;subst s'
    obtain ⟨h,same⟩:=size_ fit
    obtain ⟨zeroes,correct⟩:=(canonical C xs).mp yes
    exact ⟨h,same,(tail h).mp zeroes,(copy h) ▸ correct⟩
  · rintro ⟨h,same,z,yes⟩
    exact ⟨s,cap h same,(canonical C xs).mpr ⟨(tail h).mpr z,(copy h).symm ▸ yes⟩⟩

theorem exact (C : Circuit (Fin w)) (y : Fin w→Bool):
    Accepts (checker true) (pair (Fields.word (word C)) y)↔C.eval y=true:=by
  rw [canonical_pair]
  constructor
  · rintro ⟨_,_,_,yes⟩;exact yes
  · intro yes;exact ⟨le_rfl,fun _=>rfl,fun j h=>by have:=j.isLt;omega,yes⟩

theorem fixed_verifier (mode : Bool):∃V : Verifier,V.decider=checker mode:=by
  obtain ⟨C,d,checks⟩:=clock mode
  refine ⟨⟨checker mode,C,d,?_⟩,rfl⟩
  intro z;obtain ⟨t,cap,stop,_⟩:=checks z;exact ⟨t,cap,stop⟩

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.canonical_pair
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.exact

