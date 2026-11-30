import Paper7.NativeArithmeticQueryCount
import Paper7.NativeBooleanPublicPrefix
import Paper7.NativeBooleanInputLists

/-! A counting query with only the original private choices as inputs.
All public weight-file bits are installed by actual constant records. -/
namespace Paper7.NativeArithmeticFile.Threshold.Query
open FinitePrecision NativeBinary
open scoped BigOperators

def publicFile (w n : ℕ) (ps : List (Instruction w)):=file (NativeBoolean.Evaluation.count (n+w) ps.length) ps

theorem query_inputs (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) :
    (description C e w n ps.length N).inputs=(publicFile w n ps).length+(n+w):=by
  change inputTerm.eval (values w n ps.length N)=_
  rw [input_term]
  simp only [publicFile,file_length]
  rfl

def closedDescription (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) : NativeBoolean.Description:=
  ⟨n+w,1,NativeBoolean.Specialize.specialized (publicFile w n ps) (n+w) (description C e w n ps.length N).body⟩

theorem query_valid (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) :
    NativeBoolean.Valid (18*((publicFile w n ps).length+(n+w)+1)) (description C e w n ps.length N).body:=by
  have h:=WordSimulation.MultiTape.FamilyTableau.description_valid verifier parameters inputTerm supportTerm (clockTerm C e) resultTerm (values w n ps.length N)
  change NativeBoolean.Valid (18*((description C e w n ps.length N).inputs+1)) (description C e w n ps.length N).body at h
  rw [query_inputs] at h
  exact h

theorem closed_valid (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) :
    NativeBoolean.Valid (18*(n+w+1)) (closedDescription C e w n ps N).body:=
  NativeBoolean.Specialize.specialized_valid _ _ _ (query_valid C e w n ps N)

theorem same_inputs (w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (z : Fin (n+w)→Bool) :
    List.ofFn (NativeBoolean.Specialize.inputBits (publicFile w n ps) z)=List.ofFn (rawBits w n ps N z):=by
  unfold rawBits
  rw [file_bits]
  unfold NativeBoolean.Specialize.inputBits
  rw [List.ofFn_add]
  simp only [Fin.append_left',Fin.append_right,List.ofFn_get]
  rfl

theorem closed_value (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) (z : Fin (n+w)→Bool) :
    NativeBoolean.run (closedDescription C e w n ps N).body
      (NativeBoolean.initial (R:=Word 1) (NativeBoolean.inputPorts (n+w)) z) 0=nativeValue C e w n ps N z:=by
  change NativeBoolean.run (NativeBoolean.Specialize.specialized _ _ _) _ 0=_
  rw [NativeBoolean.Specialize.specialized_value _ _ _ (query_valid C e w n ps N),
    NativeBoolean.initial_same_file _ _ (same_inputs w n ps N z)]
  rfl

noncomputable def closedCount (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ):=
  Nat.card {z:Fin (n+w)→Bool // NativeBoolean.run (closedDescription C e w n ps N).body
    (NativeBoolean.initial (R:=Word 1) (NativeBoolean.inputPorts (n+w)) z) 0=1}

theorem closed_count (C e w n : ℕ) (ps : List (Instruction w)) (N : ℕ) :
    closedCount C e w n ps N=nativeCount C e w n ps N:=by
  unfold closedCount
  simp only [closed_value]
  rfl

theorem weighted_closed : ∃C e : ℕ,∀(w n : ℕ) (ps : List (Instruction w)) (N : ℕ),
    n+w≤N → ps.length≤N → Valid (NativeBoolean.Evaluation.base (n+w)) ps →
    ∀f : (Fin n→Bool)→Word w,(∀x y,value w n ps x y=f x) →
      closedCount C e w n ps N=∑x,(f x).val ∧ (closedCount C e w n ps N:Word w)=∑x,f x:=by
  obtain ⟨C,e,works⟩:=weighted_native
  refine ⟨C,e,?_⟩
  intro w n ps N hn hg valid f meaning
  rw [closed_count]
  exact works w n ps N hn hg valid f meaning

#print axioms closed_valid
#print axioms weighted_closed
end Paper7.NativeArithmeticFile.Threshold.Query
