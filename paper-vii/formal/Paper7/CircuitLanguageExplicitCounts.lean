import Paper7.CircuitLanguageExplicitVerifier

/-! The fixed polynomial witness width is precisely the full file
length plus one. Appending only zeroes gives a bijection, so a
malformed auxiliary suffix contributes no extra accepting paths. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding ReductionLanguages

def padded {w W : ℕ} (x : Fin w→Bool) (j : Fin W):Bool:=if h:j.val<w then x ⟨j.val,h⟩ else false
theorem exact_prefix {w W : ℕ} (h:w≤W) (x : Fin w→Bool):(fun i=>padded x (Fin.castLE h i))=x:=by
  funext i;simp [padded,i.isLt]

def assignmentEquiv (C : Circuit (Fin w)) (W : ℕ) (fit : w≤W) :
    {x : Fin w→Bool // C.eval x=true} ≃ {y : Fin W→Bool // Accepts (checker false) (pair (Fields.word (word C)) y)} where
  toFun x:=⟨padded x.val,(canonical_pair false C _).mpr ⟨fit,fun impossible=>by contradiction,
    fun j h=>dif_neg (by omega),by rw [exact_prefix];exact x.property⟩⟩
  invFun y:=⟨fun j=>y.val (Fin.castLE fit j),by obtain ⟨_,_,_,yes⟩:=(canonical_pair false C y.val).mp y.property;exact yes⟩
  left_inv x:=Subtype.ext (exact_prefix fit x.val)
  right_inv y:=by
    apply Subtype.ext;funext i
    by_cases low:i.val<w
    · exact dif_pos low
    · have pad_:=((canonical_pair false C y.val).mp y.property).choose_spec.2.1 i (by omega)
      exact (dif_neg low).trans pad_.symm

theorem pinned (C : Circuit (Fin w)):w≤(word C).length:=by
  rw [word_length];exact (dimensions (shape C)).2.2.1

theorem paths : ∃V : Verifier,V.decider=checker false ∧ ∀w (C : Circuit (Fin w)),
    Nat.card {y : Fin ((word C).length+1)→Bool // Accepts V.decider (pair (Fields.word (word C)) y)}=
      Nat.card {x : Fin w→Bool // C.eval x=true}:=by
  obtain ⟨V,h⟩:=fixed_verifier false
  refine ⟨V,h,fun w C=>?_⟩;rw [h]
  exact Nat.card_congr (assignmentEquiv C _ ((pinned C).trans (Nat.le_succ _))).symm

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.paths

