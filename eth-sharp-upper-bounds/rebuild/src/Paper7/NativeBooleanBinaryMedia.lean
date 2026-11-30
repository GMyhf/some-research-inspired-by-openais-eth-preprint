import Paper7.NativeBooleanBinaryCode
import Paper7.NativeBooleanQueryFields
import Paper7.WordMultiTapeScatteredRead
import Paper7.NativeBooleanRawEvaluation

/-! Standard binary pair fields reproduce every track of the genuine
raw arithmetic evaluator, including all blank work cells and zero heads. -/
namespace Paper7.NativeBoolean.BinaryQuery
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
open ReductionLanguages CircuitLanguages NativeBinary
open WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter ScatteredInput
open BinaryCode NativeArithmeticFile

theorem symbol_lane (xs : List Symbol) (h : Fin 7) (z : ℤ) :
    memory (xs.map (fun s=>digits s h)) z=digits (Streaming.sym .blank xs z) h:=by
  unfold memory Streaming.sym
  by_cases neg:z<0
  · rw [if_pos neg,if_pos neg];rfl
  · rw [if_neg neg,if_neg neg,List.getElem?_map]
    cases xs[z.toNat]? <;> rfl

theorem package_read (xs : List Symbol) (y : Fin w→Bool) (h : Fin 7) (z : ℤ) :
    (ScatteredInput.Field.mk (7*xs.length+1) xs.length 7 h.val).read (rawPair (encode xs) y) z=
      digits (Streaming.sym .blank xs z) h:=by
  rw [←symbol_lane]
  apply field_list _ _ _ (by simp) _ z
  intro i
  let j:Fin xs.length:=⟨i.val,by simpa only [List.length_map] using i.isLt⟩
  have address : (ScatteredInput.Field.mk (7*xs.length+1) xs.length 7 h.val).index i.val=
      (encode xs).1+1+(finProdFinEquiv (j,h)).val:=by
    change 7*xs.length+1+7*i.val+h.val=xs.length*7+1+(h.val+7*j.val)
    dsimp [j]
    omega
  rw [address,pair_public,encode_at]
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem choice_read (xs : List Symbol) (y : Fin (7*xs.length+1)→Bool) (z : ℤ) :
    (ScatteredInput.Field.mk (14*xs.length+1) (7*xs.length+1) 1 0).read (rawPair (encode xs) y) z=
      memory (List.ofFn y) z:=by
  apply field_bits
  intro i
  have address : (ScatteredInput.Field.mk (14*xs.length+1) (7*xs.length+1) 1 0).index i.val=
      (encode xs).1+1+(encode xs).1+i.val:=by
    change 14*xs.length+1+1*i.val+0=xs.length*7+1+xs.length*7+i.val
    omega
  rw [address,pair_choice]

def control (F : Family 3):=(Handoff.start F (⟨0,0,[]⟩:Description) []).register
def originalFields (F : Family 3) (L : Term d):=fields (Handoff.packageLane F) (Handoff.originalLane F) L

theorem control_independent (F : Family 3) (D : Description) (xs : List Bool) :
    (Handoff.start F D xs).register=(Handoff.start F (⟨0,0,[]⟩:Description) []).register:=by
  simp only [Handoff.start,Sequential.leftState,Handoff.prefixStart,Handoff.firstStart,Handoff.rawStart,Sequential.transfer]

theorem actual_media (F : Family 3) (D : Description) (y : Fin (7*D.write.length+1)→Bool)
    (L : Term d) (v : Fin d→ℕ) (size : L.eval v=D.write.length) :
    state (control F) (evaluated (originalFields F L) v) (rawPair (query D) y)=
      Handoff.start F D (List.ofFn y):=by
  obtain ⟨heads,media⟩:=Handoff.initial_media F D (List.ofFn y)
  apply Config.mk.injEq .. |>.mpr
  refine ⟨(control_independent F D (List.ofFn y)).symm,heads.symm,?_⟩
  funext i z h
  change ScatteredInput.media (evaluated (originalFields F L) v) (rawPair (query D) y) i z h=(Handoff.start F D (List.ofFn y)).tape i z h
  rw [media]
  unfold ScatteredInput.media evaluated originalFields fields
  by_cases package:i=Handoff.packageLane F
  · rw [if_pos package,if_pos package]
    by_cases track:h.val<7
    · rw [if_pos track,dif_pos track]
      simp only [Option.map_some,Option.getD_some,Field.values]
      rw [(sizes L v).2.1,size]
      exact package_read D.write y ⟨h.val,track⟩ z
    · rw [if_neg track,dif_neg track];rfl
  · rw [if_neg package,if_neg package]
    by_cases choice:i=Handoff.originalLane F
    · rw [if_pos choice]
      by_cases track:h=0
      · rw [if_pos ⟨choice,track⟩]
        simp only [Option.map_some,Option.getD_some,Field.values]
        rw [(sizes L v).2.2.1,(sizes L v).2.2.2.1,size]
        simpa only [Handoff.bitTape,if_pos track] using choice_read D.write y z
      · rw [if_neg (fun bad=>track bad.2)]
        simp only [Option.map_none,Option.getD_none,Handoff.bitTape,if_neg track]
    · rw [if_neg choice,if_neg (fun bad=>choice bad.1)];rfl

#print axioms actual_media
end Paper7.NativeBoolean.BinaryQuery
