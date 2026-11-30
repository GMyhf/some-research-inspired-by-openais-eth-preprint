import Paper7.NativeBooleanInputBank
import Paper7.NativeBinaryInitialize
import Paper7.NativeArithmeticExecution

/-! The initialized bank reads only the original n Boolean input cells.
The extra eighteen-way copies and public-zero anchor are produced by
actual bit rows. No pre-expanded input bank is assumed. -/
namespace Paper7.NativeBoolean
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision

def bankSources (raw : ℕ) : ℕ→List (Option ℕ)
  | 0=>List.replicate 18 none
  | n+1=>bankSources raw n++List.replicate 18 (some (raw+n))

theorem bank_sources_length (raw n : ℕ) : (bankSources raw n).length=18*(n+1) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [bankSources,List.length_append,List.length_replicate,ih];omega

def sourceAt (raw j : ℕ) : Option ℕ:=if j<18 then none else some (raw+(j/18-1))

theorem bank_sources_at (raw n j : ℕ) (hj : j<18*(n+1)) :
    (bankSources raw n)[j]?=some (sourceAt raw j) := by
  induction n with
  | zero=>
    have low : j<18:=by omega
    simp only [bankSources,List.getElem?_replicate,sourceAt,if_pos low]
  | succ n ih=>
    by_cases old : j<18*(n+1)
    · rw [bankSources,List.getElem?_append_left (by rw [bank_sources_length];exact old)]
      exact ih old
    · have rest : j-18*(n+1)<18:=by omega
      have notlow : ¬j<18:=by omega
      have quotient : j/18-1=n:=by omega
      rw [bankSources,List.getElem?_append_right (by rw [bank_sources_length];omega),bank_sources_length]
      simp only [List.getElem?_replicate,rest,ite_true,sourceAt,if_neg notlow,quotient]

theorem bank_sources_ready (raw n bank : ℕ) (fit : raw+n≤bank) :
    ∀o∈bankSources raw n,Ready bank o := by
  intro o ho a ha
  obtain ⟨j,hj⟩:=List.getElem_of_mem ho
  have bound : j<(bankSources raw n).length:=hj.choose
  have at_:=bank_sources_at raw n j (by rw [←bank_sources_length raw n];exact bound)
  have picked : (bankSources raw n)[j]?=some o:=by rw [List.getElem?_eq_getElem bound];exact congrArg some hj.choose_spec
  rw [picked] at at_
  have eq : o=sourceAt raw j:=Option.some.inj at_
  rw [eq,sourceAt] at ha
  split at ha
  · contradiction
  next low=>
    have index : j/18-1<n:=by rw [bank_sources_length] at bound;omega
    have ae:=Option.some.inj ha
    omega

theorem source_at_value (w raw n j : ℕ) (x : Fin n→Bool) (m : ℤ→Bool)
    (hj : j<18*(n+1)) (loaded : ∀i : Fin n,m (raw+i.val)=x i) :
    sourceValue w m (sourceAt raw j)=bankWord (R:=Word w) n x j := by
  by_cases low : j<18
  · simp only [sourceAt,if_pos low,sourceValue,bankWord]
  · have index : j/18-1<n:=by omega
    simp only [sourceAt,if_neg low,sourceValue,bankWord,dif_pos index]
    exact congrArg bit (loaded ⟨j/18-1,index⟩)

theorem initialized_bank (w raw n bank : ℕ) (x : Fin n→Bool) (m : ℤ→Bool)
    (fit : raw+n≤bank) (loaded : ∀i : Fin n,m (raw+i.val)=x i) :
    NativeArithmeticFile.StateAt w bank (18*(n+1))
      (rows 0 m (initializeRows w (bankSources raw n) bank)) (bankWord n x) := by
  intro j hj
  let i:Fin (bankSources raw n).length:=⟨j,by rw [bank_sources_length];exact hj⟩
  have value:=initialize_value w (bankSources raw n) bank m (bank_sources_ready raw n bank fit) i
  have source : (bankSources raw n).get i=sourceAt raw j:=by
    apply Option.some.inj
    rw [←bank_sources_at raw n j hj,List.getElem?_eq_getElem i.isLt]
    rfl
  rw [source,source_at_value w raw n j x m hj loaded] at value
  exact value

#print axioms initialized_bank
end Paper7.NativeBoolean
