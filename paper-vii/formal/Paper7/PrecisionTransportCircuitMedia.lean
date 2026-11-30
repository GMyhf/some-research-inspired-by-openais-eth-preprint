import Paper7.NativeBooleanBinaryMedia
import Paper7.NativeDfsFileArguments

/-! The arithmetic interpreter receives a public circuit's seven-track
symbol code and exactly its original input literals on the two physical
read tapes. The source may have arbitrary input length and width. -/
noncomputable section
namespace Paper7.NativeValueOracle.CircuitMedia
open NativeBoolean NativeBoolean.BinaryCode NativeBoolean.BinaryQuery NativeArithmeticFile NativeBinary
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter ScatteredInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
variable {q k d:ℕ}
def lanes (F:Family 3) (L n:Term d) (i:Fin (NativeArithmeticFile.Handoff.Layout.lanes Handoff.sourceSize (Handoff.targetSize F))) (h:Fin 9):Option (ScatteredInput.Field (Term d)):=
  if i=Handoff.packageLane F then if h.val<7 then some ⟨publicBase L,L,7,h.val⟩ else none
  else if i=Handoff.originalLane F ∧ h=0 then some ⟨choiceBase L,n,1,0⟩ else none
abbrev size (L n:Term d):=(choiceBase L).plus n
theorem valid (F:Family 3) (L n:Term d) (v:Fin d→ℕ):
    ∀i h f,lanes F L n i h=some f→(f.values v).valid ((size L n).eval v):=by
  let L':=L.eval v;let n':=n.eval v
  have start:(choiceBase L).eval v=14*L'+1:=(sizes L v).2.2.1
  have p:(publicBase L).eval v=7*L'+1:=(sizes L v).2.1
  have length_:(size L n).eval v=14*L'+1+n':=congrArg (·+n') start
  intro i h f hit;unfold lanes at hit
  split at hit
  · split at hit
    · cases hit;intro j hj;change (publicBase L).eval v+7*j+h.val<_
      change j<L' at hj;rw [p,length_];omega
    · cases hit
  · split at hit
    · cases hit;intro j hj;change (choiceBase L).eval v+1*j+0<_
      change j<n' at hj;rw [start,length_];omega
    · cases hit
theorem literal_read (xs:List Symbol) (x:Fin n→Bool) (z:ℤ):
    (ScatteredInput.Field.mk (14*xs.length+1) n 1 0).read (rawPair (BinaryCode.encode xs) x) z=memory (List.ofFn x) z:=by
  apply field_bits;intro i
  have at_:(ScatteredInput.Field.mk (14*xs.length+1) n 1 0).index i.val=(BinaryCode.encode xs).1+1+(BinaryCode.encode xs).1+i.val:=by
    change 14*xs.length+1+1*i.val+0=xs.length*7+1+xs.length*7+i.val;omega
  rw [at_,pair_choice]
theorem inputs (F:Family 3) (D:Description) (x:Fin D.inputs→Bool) (L n:Term d) (v:Fin d→ℕ) (codeSize:L.eval v=D.write.length) (arity:n.eval v=D.inputs):
    state (control F) (evaluated (lanes F L n) v) (rawPair (query D) x)=Handoff.start F D (List.ofFn x):=by
  obtain ⟨heads,media⟩:=Handoff.initial_media F D (List.ofFn x)
  apply Config.mk.injEq .. |>.mpr;refine ⟨(control_independent F D (List.ofFn x)).symm,heads.symm,?_⟩
  funext i z h;change ScatteredInput.media (evaluated (lanes F L n) v) (rawPair (query D) x) i z h=(Handoff.start F D (List.ofFn x)).tape i z h
  rw [media];unfold ScatteredInput.media evaluated lanes
  by_cases package:i=Handoff.packageLane F
  · simp only [if_pos package];by_cases track:h.val<7
    · rw [dif_pos track,if_pos track];simp only [Option.map_some,Option.getD_some,ScatteredInput.Field.values,(sizes L v).2.1,codeSize]
      exact package_read D.write x ⟨h.val,track⟩ z
    · rw [dif_neg track,if_neg track];rfl
  · simp only [if_neg package];by_cases choice:i=Handoff.originalLane F
    · simp only [if_pos choice];by_cases track:h=0
      · rw [if_pos ⟨choice,track⟩];simp only [Option.map_some,Option.getD_some,ScatteredInput.Field.values,(sizes L v).2.2.1,codeSize,arity]
        simpa only [Handoff.bitTape,if_pos track] using literal_read D.write x z
      · rw [if_neg (fun bad=>track bad.2)];simp only [Option.map_none,Option.getD_none,Handoff.bitTape,if_neg track]
    · have no:¬(i=Handoff.originalLane F ∧ h=0):=fun bad=>choice bad.1
      simp only [if_neg choice,if_neg no,Option.map_none,Option.getD_none]
end Paper7.NativeValueOracle.CircuitMedia
#print axioms Paper7.NativeValueOracle.CircuitMedia.inputs
