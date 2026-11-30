import Paper7.CircuitLanguageScratchRecord
import Paper7.CircuitLanguageScratchClose

/-! Streaming application of one fixed ordinary binary transducer to
an arbitrary run-time record list. The theorem charges each physical
invocation and fresh-bank preparation as well as the final rewind. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages
variable {J : Type}

def media (f : J→Word) (xs : List J) := records (xs.map f)
def spent (f g : J→Word) (T : J→ℕ) (xs : List J) :=
  (xs.map (fun j=>charge (f j).length (T j) (g j).length)).sum
def Valid (D : Decider) (out : Fin D.k) (f g : J→Word) (T : J→ℕ) (x : J) :=
  ∃t≤T x,let C:=run D.machine (D.initial (Fields.word (f x))) t
    D.stopped C ∧ C.head out=0 ∧ ∀z b,C.tape out z b=RawWriter.sourceCell (Fields.word (g x)) z b

theorem records_done (D : Decider) (out : Fin D.k) (xs : List J) (f g : J→Word) (T : J→ℕ)
    (ok : ∀j∈xs,Valid D out f g T j) (l text : Word) (o : Fin D.k→ℤ) (r : Fin D.q→Bool) :
    let q:=l++media f xs
    ∃t≤spent f g T xs,∃origin regs,travel D out (fresh (files q text l.length) o r)
      (fresh (files q (text++media g xs) q.length) origin regs) t := by
  induction xs generalizing l text o r with
  | nil=>exact ⟨0,le_rfl,o,r,by simp [media,records,travel,run]⟩
  | cons j js ih=>
    obtain ⟨u,lu,real⟩:=ok j (List.mem_cons_self ..)
    obtain ⟨s,ls,h,a,pass⟩:=realized D out o r l (f j) (media f js) text (g j) u real
    obtain ⟨w,lw,h',a',next⟩:=ih (fun i hi=>ok i (List.mem_cons_of_mem _ hi)) (l++record (f j)) (text++record (g j)) h a
    simp only [List.append_assoc] at next
    have full:=join pass next
    refine ⟨s+w,?_,h',a',?_⟩
    · change s+w≤charge (f j).length (T j) (g j).length+spent f g T js
      unfold charge at ls ⊢;omega
    · simpa only [media,records,List.map_cons,List.flatMap_cons,List.append_assoc] using full

theorem executes (D : Decider) (out : Fin D.k) (xs : List J) (f g : J→Word) (T : J→ℕ)
    (ok : ∀j∈xs,Valid D out f g T j) :
    ∃t≤spent f g T xs+(media g xs).length+2,
      let C:=run (device D out).machine ((device D out).initial (Fields.word (media f xs))) t
      (device D out).stopped C ∧ C.head (output D out)=0 ∧
        ∀z b,C.tape (output D out) z b=RawWriter.sourceCell (Fields.word (media g xs)) z b := by
  let q:=media f xs
  let text:=media g xs
  obtain ⟨u,le,o,r,rounds⟩:=records_done D out xs f g T ok [] [] (fun _=>0) D.control
  simp only [List.nil_append,List.length_nil,Nat.cast_zero] at rounds
  obtain ⟨last,done⟩:=finish D out o r q text
  have full:=join rounds last
  unfold travel at full
  rw [←original] at full
  refine ⟨u+(text.length+2),by change u+((media g xs).length+2)≤spent f g T xs+(media g xs).length+2;omega,?_⟩
  change (device D out).stopped (run _ _ _) ∧ _
  rw [full]
  refine ⟨done,?_,?_⟩
  · change (joined (externalAt q text q.length 0) (blank o) (fun _ _ _=>false)).head ((layout D.k).symm (layout D.k dst))=0
    rw [Equiv.symm_apply_apply];rfl
  · intro z b
    change (joined (externalAt q text q.length 0) (blank o) (fun _ _ _=>false)).tape ((layout D.k).symm (layout D.k dst)) z b=_
    rw [Equiv.symm_apply_apply]
    exact output_cells text z b

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.executes
