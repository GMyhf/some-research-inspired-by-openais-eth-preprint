import Paper7.NativeBooleanBinaryCandidate
import Paper7.CircuitLanguageTrackDecision

/-! Two bounded deterministic loops recover the source length and the
input count. They introduce no nondeterministic parser certificates. -/
namespace Paper7.NativeBoolean.BinaryVerifier
open ReductionLanguages WordSimulation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open CircuitLanguages.Preparation ResidueVerdict BinaryQuery

def search (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k) (C e : ℕ) :
    List Bool→{d : ℕ}→Term d→Term d→Term d→Term d→Family d
  | [],_,N,b,L,n=>candidate M ctrl package choice output C e N L n b
  | true::ls,_,N,b,_L,n=>any (next N) b
      (search M ctrl package choice output C e ls N.up (next b.up) (ResidueSlices.index _) n.up)
  | false::ls,_,N,b,L,_n=>any (next N) b
      (search M ctrl package choice output C e ls N.up (next b.up) L.up (ResidueSlices.index _))

def searchValue (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e N : ℕ) (raw : ℤ→Bool) : List Bool→ℕ→ℕ→Bool
  | [],L,n=>flag M ctrl package choice output C e N L n raw
  | true::ls,_L,n=>(List.range (N+1)).any (fun L=>searchValue M ctrl package choice output C e N raw ls L n)
  | false::ls,L,_n=>(List.range (N+1)).any (fun n=>searchValue M ctrl package choice output C e N raw ls L n)

theorem searched (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e : ℕ) (ls : List Bool) {d : ℕ} (N b L n : Term d) (v : Fin d→ℕ) (raw : ℤ→Bool)
    (room : N.eval v≤b.eval v) :
    Works (N.eval v) (search M ctrl package choice output C e ls N b L n) b v raw
      (searchValue M ctrl package choice output C e (N.eval v) raw ls (L.eval v) (n.eval v)):=by
  induction ls generalizing d with
  | nil=>exact tested M ctrl package choice output C e N L n b v raw room
  | cons a ls ih=>
    have lifted (j : ℕ) : N.up.eval (extend v j)≤(next b.up).eval (extend v j):=by
      change N.up.eval (extend v j)≤b.up.eval (extend v j)+1
      simp only [Term.lifted];omega
    cases a
    · apply alternatives _ (next N) b v raw room
      intro j _
      simpa only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using
        ih N.up (next b.up) L.up (ResidueSlices.index d) (extend v j) (lifted j)
    · apply alternatives _ (next N) b v raw room
      intro j _
      simpa only [Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last] using
        ih N.up (next b.up) (ResidueSlices.index d) n.up (extend v j) (lifted j)

def program (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k) (C e : ℕ):Family 1:=
  let N:Term 1:=.var 0
  copyBack (search M ctrl package choice output C e [true,false] N N (.constant 0) (.constant 0)) N (.constant 0)

theorem flag_true (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e N L n : ℕ) (raw : ℤ→Bool) :
    flag M ctrl package choice output C e N L n raw=true ↔
      N=21*L+2 ∧ n<L ∧ Guards raw L n ∧ observed M ctrl package choice output C e N L raw=true:=by
  by_cases h:N=21*L+2 ∧ n<L
  · rw [flag,if_pos h]
    simp only [Bool.and_eq_true,BinaryQuery.flag,decide_eq_true_eq]
    tauto
  · rw [flag,if_neg h]
    simp only [Bool.false_eq_true]
    tauto

theorem answer (M : Machine q k 9) (ctrl : Fin q→Bool) (package choice output : Fin k)
    (C e : ℕ) (x : Input) :
    FamilyDecision.answer (program M ctrl package choice output C e) x=true ↔
      ∃L n,x.1=21*L+2 ∧ n<L ∧ Guards (Streaming.sym false (CircuitLanguages.Fields.bits x)) L n ∧
        observed M ctrl package choice output C e x.1 L (Streaming.sym false (CircuitLanguages.Fields.bits x))=true:=by
  let N:Term 1:=.var 0
  let v:Fin 1→ℕ:=fun _=>x.1
  let raw:=Streaming.sym false (CircuitLanguages.Fields.bits x)
  let bit:=searchValue M ctrl package choice output C e x.1 raw [true,false] 0 0
  have all_:=searched M ctrl package choice output C e [true,false] N N (.constant 0) (.constant 0) v raw le_rfl
  have final_:Works x.1 (program M ctrl package choice output C e) (.constant 0) v raw bit:=by
    apply back
    intro m data
    exact ⟨(all_ m data).1,fun i hi=>by change i<0 at hi;omega⟩
  rw [show FamilyDecision.answer (program M ctrl package choice output C e) x=bit from (final_ raw (fun _ _=>rfl)).1]
  simp only [bit,searchValue,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,flag_true]
  constructor
  · rintro ⟨L,_,n,_,len,small,guard_,bit_⟩
    exact ⟨L,n,len,small,guard_,bit_⟩
  · rintro ⟨L,n,len,small,guard_,bit_⟩
    exact ⟨L,by omega,n,by omega,len,small,guard_,bit_⟩

#print axioms answer
end Paper7.NativeBoolean.BinaryVerifier
