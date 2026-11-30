import Paper7.NativeDfsBranchExecution
import Paper7.NativeDfsPolynomialFiles
import Paper7.NativeDfsFileOperations

/-! A single ordinary local dispatcher selects the actual branch by
the first physical bit; the unselected branch performs no work.
This is a typed bare-call combinator, not the D1 descriptor producer. -/
noncomputable section
namespace SharpETH.Compact.NativeSideDispatch
open Paper7 NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

theorem drop_then (b : Bool) (D : Decider) (d : Fin D.k) :
    ∃Z : Decider,∃o : Fin Z.k,∃C e : Nat,∀(raw output : List Bool) (t W : Nat),
      FileCall.Returns D d (Fields.word raw) (Fields.word output) t W →
      let P:=C*(raw.length+1)^e
      ∃s≤P+t,FileCall.Returns Z o (Fields.word (b::raw)) (Fields.word output) s (P+W) := by
  obtain ⟨A,a,B,k,cut⟩ := (dropOne (fun _ : List Bool=>b) id).returns
  have poly : PolyBound (fun n : Nat=>B*(n+2)^k+1) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add |
      apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,C_⟩ := poly
  refine ⟨call A a D,Preparation.slot a d,C,e,?_⟩
  intro raw output t W run
  obtain ⟨u,hu,entry⟩ := cut raw
  obtain ⟨s,hs,done⟩ := FileCall.executed A a D d _ _ _ u t u W entry run
  have hu' : u≤B*(raw.length+2)^k := hu
  have p := C_ raw.length
  let P := C*(raw.length+1)^e
  have prep : u+1≤P := by change B*(raw.length+2)^k+1≤P at p; omega
  exact ⟨s,by change s≤P+t;omega,space_mono done
    (max_le (by omega : u≤P+W) (by omega : W≤P+W))⟩

theorem binds (D : Decider) (d : Fin D.k) (R : Decider) (r : Fin R.k) :
    ∃Z : Decider,∃o : Fin Z.k,∃C e : Nat,∀(b : Bool) (raw output : List Bool) (t W : Nat),
      (if b then FileCall.Returns R r (Fields.word raw) (Fields.word output) t W
        else FileCall.Returns D d (Fields.word raw) (Fields.word output) t W) →
      let P:=C*(raw.length+1)^e
      ∃s≤P+t,FileCall.Returns Z o (Fields.word (b::raw)) (Fields.word output) s (P+W) := by
  obtain ⟨L,l,A,a,left⟩ := drop_then false D d
  obtain ⟨Q,q,B,b,right⟩ := drop_then true R r
  have poly : PolyBound (fun n : Nat=>A*(n+1)^a+B*(n+1)^b+3*(n+1)+7) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add |
      apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,C_⟩ := poly
  refine ⟨Choice.program L l Q q,Choice.output L l Q q,C,e,?_⟩
  intro side raw output t W run
  let I := Fields.word (side::raw)
  let O := Fields.word output
  let S := A*(raw.length+1)^a+B*(raw.length+1)^b
  have pay : S+3*(raw.length+1)+7≤C*(raw.length+1)^e := C_ raw.length
  have shape : I.1 = raw.length+1 := rfl
  have take_ : ∃u≤S+t,
      if Choice.Ports.observed I then FileCall.Returns Q q I O u (S+W)
      else FileCall.Returns L l I O u (S+W) := by
    cases side
    · have flag : Choice.Ports.observed I=false := Choice.observed_bit ..
      rw [flag]
      change ∃u≤S+t,FileCall.Returns L l I O u (S+W)
      obtain ⟨v,hv,res⟩ := left raw output t W run
      refine ⟨v,by dsimp [S];omega,space_mono res ?_⟩
      dsimp [S];omega
    · have flag : Choice.Ports.observed I=true := Choice.observed_bit ..
      rw [flag]
      change ∃u≤S+t,FileCall.Returns Q q I O u (S+W)
      obtain ⟨v,hv,res⟩ := right raw output t W run
      refine ⟨v,by dsimp [S];omega,space_mono res ?_⟩
      dsimp [S];omega
  obtain ⟨v,hv,res⟩ := take_
  obtain ⟨s,hs,done⟩ := Choice.selected L l Q q I O v (S+W) res
  let P := C*(raw.length+1)^e
  refine ⟨s,by change s≤P+t;rw [shape] at hs;omega,space_mono done ?_⟩
  rw [shape]
  exact max_le (by omega) (by omega)

#print axioms drop_then
#print axioms binds
end SharpETH.Compact.NativeSideDispatch
