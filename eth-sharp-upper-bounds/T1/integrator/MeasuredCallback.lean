import Paper7.NativeDfsPolynomialFiles

noncomputable section
namespace SharpETH.Ordinary
open Paper7 NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation Relativized ReductionLanguages FiniteControl

/-- The physical continuation of CP74 Files.callback, with charged file
computations that need only be correct and bounded on well-formed sources. -/
theorem measured_callback {α : Type} {a request answer result : α→Files.Word}
    (before : Computes a request)
    (after_ : Computes (fun i => pair (answer i) (a i)) result)
    (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ i t W,
      FileCall.Returns D d (Fields.word (request i)) (Fields.word (answer i)) t W →
      let P := C*((a i).length+(answer i).length+1)^e
      ∃ u ≤ P+t, FileCall.Returns Z o (Fields.word (a i)) (Fields.word (result i)) u (P+W) := by
  obtain ⟨A,k,B,d1,prepare⟩ := before
  obtain ⟨R,r,H,d2,resume_⟩ := after_
  have poly_ : PolyBound (fun n => 3*n+20+B*(n+1)^d1+H*(3*n+2)^d2+7*n) := by
    repeat' first | exact PolyBound.identity | apply PolyBound.constant | apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨C,e,poly⟩ := poly_
  refine ⟨FileCall.continuation A k D d R,FileCall.endPort A k D d R r,C,e,?_⟩
  intro i t W ext
  let L := (a i).length+(answer i).length
  let P := C*(L+1)^e
  let S := B*((a i).length+1)^d1
  let T := H*((pair (answer i) (a i)).length+1)^d2
  obtain ⟨p,hp,pre⟩ := prepare i
  obtain ⟨z,hz,post⟩ := resume_ i
  have lens : (pair (answer i) (a i)).length = 2*(answer i).length+(a i).length+1 := by
    change (Fields.unary _++(_++_)).length=_
    rw [List.length_append,List.length_append,ResidueSegments.unary_length]
    omega
  have A0 : (a i).length ≤ L := Nat.le_add_right ..
  have A1 : (answer i).length ≤ L := Nat.le_add_left ..
  have zcap : T ≤ H*(3*L+2)^d2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [lens];omega) _)
  have pcap : S ≤ B*(L+1)^d1 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have pe : 3*L+20+B*(L+1)^d1+H*(3*L+2)^d2+7*L≤P := poly L
  have post' : FileCall.Returns R r
      (Fields.word (Counter.Tagged.pairWord (Fields.bits (Fields.word (answer i))) (Fields.bits (Fields.word (a i)))))
      (Fields.word (result i)) z T := by simpa only [Fields.bits_word] using post
  obtain ⟨u,hu,run_⟩ := FileCall.resumed A k D d R r _ _ _ _ p t z S W T pre ext post'
  change u≤3*(a i).length+5+p+t+z+(5*(answer i).length+2*(a i).length+6)+4 at hu
  change p≤S at hp
  change z≤T at hz
  refine ⟨u,by change u≤P+t;omega,space_mono run_ ?_⟩
  change max (max (3*(a i).length+5) (max S W)+(5*(answer i).length+2*(a i).length+6)) T≤P+W
  omega

#print axioms measured_callback
end SharpETH.Ordinary
