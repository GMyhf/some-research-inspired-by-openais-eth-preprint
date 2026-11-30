import Paper7.CircuitLanguageScratchLoadPass
import Paper7.CircuitLanguageScratchExportEnd

/-! From a fresh scratch bank at its current physical coordinates,
decode the next complete input as the original transducer's exact
initial configuration. The scratch origin may differ on each tape. -/
namespace Paper7.CircuitLanguages.Preparation.Scratch.Map
open FiniteControl WordSimulation.MultiTape Relativized Relativized.Counter ReductionLanguages

theorem original_input (D : Decider) (out : Fin D.k) (x : Word) (o : Fin D.k→ℤ) :
    positioned (loaded (input D out) o x) o=memory (slide o (D.initial (Fields.word x))) := by
  unfold positioned memory slide loaded
  congr 1
  · funext i;change o i=o i+0;omega
  · funext i z b
    change (if i=input D out then outTape x.reverse (z-o i) b else false)=(D.initial (Fields.word x)).tape i (z-o i) b
    rw [source_cells,output_cells]
    have same : i=input D out ↔ i.val=0 := ⟨fun eq=>congrArg Fin.val eq,fun eq=>Fin.ext eq⟩
    by_cases h:i=input D out
    · rw [if_pos h,if_pos (same.mp h)]
    · rw [if_neg h,if_neg (fun z=>h (same.mpr z))]

theorem opened (D : Decider) (out : Fin D.k) (o : Fin D.k→ℤ) (r : Fin D.q→Bool)
    (l x tail text : Word) :
    let q:=l++(record x++tail)
    let c:=slide o (D.initial (Fields.word x))
    let E:=seen (input D out) o x.length
    Covers (memory c) E ∧ Span E o x.length ∧
      travel D out (fresh (files q text l.length) o r)
        (framed (files q text (l++record x).length) (memory c) (flags E) compute c.register) (3*x.length+4) := by
  let h:=input D out
  let E:=seen h o x.length
  let c:=slide o (D.initial (Fields.word x))
  let q:=l++(record x++tail)
  have cov : Covers (memory c) E := by
    rw [←original_input]
    refine ⟨fun i=>?_,(covered_input h o x).2⟩
    by_cases same:i=h <;> simp [positioned,E,seen,raised,same]
  have span : Span E o x.length := by
    intro i;by_cases same:i=h <;> simp [E,seen,raised,same]
  have first : travel D out (fresh (files q text l.length) o r)
      (framed (files q text l.length) (loaded h o []) (flags (seen h o 0)) scan r) 1 := by
    cases x with
    | nil=>simpa only [q,record,pairs,List.flatMap_nil,List.nil_append,List.singleton_append] using started D out o r l tail text false
    | cons b t=>simpa only [q,record,pairs,List.flatMap_cons,List.cons_append,List.nil_append,List.append_assoc,List.singleton_append] using (started D out o r l (b::(pairs t++false::tail)) text true)
  have second:=read_all D out o r l [] x tail text
  have pos : ((l++record x).length:ℤ)=l.length+2*x.length+1 := by simp [record,pairs_size];ring
  have Q : travel D out (framed (files q text l.length) (loaded h o []) (flags (seen h o 0)) scan r)
      (framed (files q text (l++record x).length) (loaded h o x) (flags E) seek r) (2*x.length+1) := by
    rw [pos]
    simpa only [q,record,List.append_assoc,List.singleton_append,List.length_nil,Nat.zero_sub,List.nil_append,E,h] using second
  have last:=seek_end D out (files q text (l++record x).length) o r x
  dsimp only at last
  rw [original_input] at last
  have joined:=join first (join Q last)
  rw [show 1+(2*x.length+1+(x.length+2))=3*x.length+4 by omega] at joined
  exact ⟨cov,span,joined⟩

end Paper7.CircuitLanguages.Preparation.Scratch.Map
#print axioms Paper7.CircuitLanguages.Preparation.Scratch.Map.opened
