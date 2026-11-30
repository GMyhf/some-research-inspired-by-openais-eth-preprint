import Paper7.NativeBooleanBinarySearch
import Paper7.NativeBooleanOriginalGuard
import Paper7.NativeBooleanPaddedMedia

/-! On a genuine original query the two deterministic searches select
exactly its actual dimensions. Every accepted extra witness bit is zero. -/
namespace Paper7.NativeBoolean.StandardCount
set_option maxRecDepth 12000
open ReductionLanguages CircuitLanguages CircuitLanguages.Preparation
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter NativeArithmeticFile
open BinaryCode BinaryQuery BinaryVerifier

@[irreducible] def family (F : Family 3) (C e : ℕ):Family 1:=
  BinaryVerifier.program (Handoff.fullMachine F) (control F) (Handoff.packageLane F)
    (Handoff.originalLane F) (Handoff.dataLane F) C e

def observed (F : Family 3) (C e N : ℕ) (D : Description) (y : Fin (7*D.write.length+1)→Bool):Bool:=
  BinaryVerifier.observed (Handoff.fullMachine F) (control F) (Handoff.packageLane F)
    (Handoff.originalLane F) (Handoff.dataLane F) C e N D.write.length (rawPair (query D) y)

theorem pair_length (D : Description) (y : Fin (7*D.write.length+1)→Bool) :
    (pair (query D) y).1=21*D.write.length+2:=by
  change D.write.length*7+1+(D.write.length*7+(7*D.write.length+1))=21*D.write.length+2
  omega

theorem paired (F : Family 3) (C e : ℕ) (D : Description) (y : Fin (7*D.write.length+1)→Bool) :
    FamilyDecision.answer (family F C e) (pair (query D) y)=true ↔
      tailZero D.inputs y ∧ observed F C e (21*D.write.length+2) D y=true:=by
  rw [family,BinaryVerifier.answer]
  simp only [pair_length]
  change (∃L n,21*D.write.length+2=21*L+2 ∧ n<L ∧ Guards (rawPair (query D) y) L n ∧
    BinaryVerifier.observed (Handoff.fullMachine F) (control F) (Handoff.packageLane F)
      (Handoff.originalLane F) (Handoff.dataLane F) C e (21*D.write.length+2) L (rawPair (query D) y)=true) ↔ _
  constructor
  · rintro ⟨L,n,len,small,guard_,bit_⟩
    have eq:L=D.write.length:=by omega
    subst L
    obtain ⟨_,tail_⟩:=(original_guard D y n small).mp guard_
    exact ⟨tail_,bit_⟩
  · rintro ⟨tail_,bit_⟩
    exact ⟨D.write.length,D.inputs,rfl,input_small D,
      (original_guard D y D.inputs (input_small D)).mpr ⟨rfl,tail_⟩,bit_⟩

theorem witness_fits (D : Description) : D.inputs≤7*D.write.length+1:=by have:=input_small D;omega

theorem original_run (F : Family 3) (C e N : ℕ) (D : Description) (y : Fin (7*D.write.length+1)→Bool)
    (zeros : tailZero D.inputs y) :
    observed F C e N D y=(MultiTape.run (Handoff.fullMachine F)
      (Handoff.start F D (List.ofFn (restricted (witness_fits D) y))) (C*(N+1)^e)).tape (Handoff.dataLane F) 0 0:=by
  let L:Term 0:=.constant D.write.length
  let v:Fin 0→ℕ:=fun i=>nomatch i
  have media:=actual_media F D y L v rfl
  rw [originalFields,fields_value] at media
  change ScatteredInput.state (control F) (lanes (Handoff.packageLane F) (Handoff.originalLane F) D.write.length)
    (rawPair (query D) y)=Handoff.start F D (List.ofFn y) at media
  unfold observed BinaryVerifier.observed
  rw [media,restricted_start F D _ (witness_fits D) y zeros]

#print axioms paired
#print axioms original_run
end Paper7.NativeBoolean.StandardCount
