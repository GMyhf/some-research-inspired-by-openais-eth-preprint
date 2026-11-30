import Paper7.CircuitLanguageFamilyFileHome
import Paper7.CircuitLanguageFamilyFileRaw
import Paper7.CircuitLanguagePhysicalPreimage

/-! A fixed selected-output row family on an original raw input becomes
an ordinary, reusable polynomial-time transducer in the project's
standard many-one composition interface. -/
namespace Paper7.CircuitLanguages.Preparation.FamilyFile
open WordSimulation WordSimulation.MultiTape ReductionLanguages CounterCode.Stmt.Emitter

namespace Home
def registers (D : Decider):=Sequential.registers false (Sequential.registers false (glyph .first) D.control) (glyph .first)
def decider (D : Decider) (out : Fin D.k):Decider:=⟨_,_,physical D.machine out D.control,registers D,0⟩
theorem initial_raw (D : Decider) (out : Fin D.k) (x : Input):
    source (D.initial x) out=TrackPairs.raw (b:=2) (registers D) x:=by
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext i;change (if i=out then (0:ℤ) else 0)=0;simp
  · funext i z h
    change medium out (D.initial x) zeroes i z h=_
    by_cases neg:z<0
    · fin_cases h <;>simp [medium,Decider.initial,MultiTape.initial,initialCell,neg,seedValue,Decider.inputStart,not_le.mpr neg,zeroes]
    · by_cases inside:z.toNat<x.1
      · by_cases src:i.val=0
        · fin_cases h <;>simp [medium,Decider.initial,MultiTape.initial,initialCell,neg,inside,seedValue,
              Decider.inputStart,src,not_lt.mp neg,zeroes]
        · fin_cases h <;>simp [medium,Decider.initial,MultiTape.initial,initialCell,neg,inside,seedValue,
              Decider.inputStart,src,zeroes]
      · fin_cases h <;>simp [medium,Decider.initial,MultiTape.initial,initialCell,neg,inside,seedValue,Decider.inputStart,zeroes]

theorem converts (D : Decider) (out : Fin D.k) (f : Input→List Bool) (P : ℕ→ℕ)
    (emits : EmitsWithin D out f P):PrintsWithin (decider D out) (port out) (fun x=>Fields.word (f x)) (fun n=>2*P n+6):=by
  intro x;obtain ⟨u,hu,halt,pos,bits⟩:=emits x
  have at0:(D.initial x).head out=0:=rfl
  have reached:=(reach D.machine (D.initial x) u out).2;rw [at0,pos] at reached
  obtain ⟨t,ht,stop,home,cells⟩:=executed D.machine (D.initial x) out (f x) u at0 halt pos bits
  have eq:(decider D out).initial x=initial (D.initial x) out:=by
    rw [initial,initial_raw];exact TrackPairs.initial (b:=2) _ _ _ x
  refine ⟨t,by change t≤2*P x.1+6;omega,?_,?_,?_⟩
  · change (decider D out).machine.table.get (code (read (run _ _ t)))=none;rw [eq];exact stop
  · rw [eq];exact home
  · rw [eq];exact cells
end Home

def transducer (F : Family 1) (s : Selection 1):=Home.decider (unframed F s) (rawPort F s)
def output (F : Family 1) (s : Selection 1):=Home.port (rawPort F s)
theorem files (F : Family 1) (s : Selection 1):∃C e : ℕ,PrintsWithin (transducer F s) (output F s)
    (fun x=>Fields.word (original F s x)) (fun n=>C*(n+1)^e):=by
  obtain ⟨C,e,printer⟩:=raw F s
  have framed:=Home.converts (unframed F s) (rawPort F s) (original F s) (fun n=>C*(n+1)^e) printer
  refine ⟨2*C+6,e,?_⟩;intro x;obtain ⟨t,ht,stop,home,file_⟩:=framed x
  change t≤2*(C*(x.1+1)^e)+6 at ht
  have pos:0<(x.1+1)^e:=pow_pos (by omega) _
  exact ⟨t,by change t≤(2*C+6)*(x.1+1)^e;rw [Nat.add_mul,Nat.mul_assoc];omega,stop,home,file_⟩

end Paper7.CircuitLanguages.Preparation.FamilyFile
#print axioms Paper7.CircuitLanguages.Preparation.FamilyFile.files


