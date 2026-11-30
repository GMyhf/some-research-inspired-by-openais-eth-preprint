import Paper7.CircuitSparseResidues
import Paper7.CircuitLanguageFields

/-! Actual original-word residue scans and self-delimiting query strings.
Only the public prime collection depends on length. The last field is
obtained from the particular input's bits by a one-pass recurrence. -/

namespace Paper7.CircuitLanguages.Sparse
open Fields FiniteThreshold ReductionLanguages

def step (p r : ℕ) (b : Bool) := let t := 2*r+b.toNat; if t<p then t else t-p

theorem step_mod (p r : ℕ) (b : Bool) (small : r<p) : step p r b=(2*r+b.toNat)%p := by
  have bit : b.toNat≤1 := by cases b <;> decide
  by_cases lo : 2*r+b.toNat<p
  · simp [step,lo,Nat.mod_eq_of_lt lo]
  · have less : 2*r+b.toNat-p<p := by omega
    rw [Nat.mod_eq_sub_mod (by omega : p≤2*r+b.toNat),Nat.mod_eq_of_lt less]
    simp [step,lo]

def scan (p : ℕ) : (n:ℕ)→(Fin n→Bool)→ℕ→ℕ
  | 0,_,r => r
  | n+1,x,r => scan p n (fun i => x i.succ) (step p r (x 0))

theorem scan_value (p : ℕ) (positive : 0<p) (n : ℕ) (x : Fin n→Bool) (r : ℕ) (small : r<p) :
    scan p n x r=(r*2^n+number x)%p := by
  induction n generalizing r with
  | zero => simp [scan,number,Nat.mod_eq_of_lt small]
  | succ n ih =>
    rw [scan,ih (fun i => x i.succ) _ (by rw [step_mod _ _ _ small]; exact Nat.mod_lt _ positive),
      step_mod _ _ _ small]
    have form : r*2^(n+1)+number x=(2*r+(x 0).toNat)*2^n+number (fun i => x i.succ) := by
      rw [number,pow_succ]
      cases h : x 0 <;> simp <;> ring
    rw [form]
    exact ((Nat.mod_modEq (2*r+(x 0).toNat) p).mul_right (2^n)).add_right _

structure Question where
  d : ℕ
  n : ℕ
  p : ℕ
  r : ℕ
deriving DecidableEq

def Question.write (q : Question) := unary q.d++(natField q.n++(natField q.p++natField q.r))

def Question.read (s : List Bool) : Option Question := do
  let (d,t) ← CircuitEncoding.Code.readUnary s
  let (n,t) ← readNat t
  let (p,t) ← readNat t
  let (r,t) ← readNat t
  if t.isEmpty then return ⟨d,n,p,r⟩ else none

theorem Question.roundtrip (q : Question) : read q.write=some q := by
  have last := read_field q.r []
  simp only [List.append_nil] at last
  simp [read,write,read_unary,read_field,last]

def queryLanguage (L : Language) (k : ℕ) (x : Input) := ∃q,Question.read (bits x)=some q ∧ residueQuestion L k q.n q.d q.p q.r

def questions (x : Fin n→Bool) (d : ℕ) :=
  (first (quantity n d)).map (fun p => (Question.mk d n p (scan p n x 0)).write)

def solve (D : Input→Bool) (x : Fin n→Bool) (d : ℕ) := (questions x d).all (fun q => D (word q))

theorem word_answers (D : Input→Bool) (L : Language) (k n d : ℕ) (ok : n≤d^k)
    (density : (slice L n).card≤2^d) (interprets : ∀z,D z=true ↔ queryLanguage L k z) (x : Fin n→Bool) :
    solve D x d=true ↔ L ⟨n,x⟩ := by
  let ask (p r : ℕ) := D (word (Question.mk d n p r).write)
  have query (p r : ℕ) : ask p r=true ↔ residueQuestion L k n d p r := by simp [ask,interprets,queryLanguage,bits_word,Question.roundtrip]
  rw [←original L k n d ok density ask query x,solve,decideWith,questions,List.all_eq_true,List.all_eq_true]
  constructor
  · intro h p hp
    have prime := ((exact_list (quantity n d)).2.2 p hp).1
    have val := h _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
    simpa [ask,scan_value p prime.pos n x 0 prime.pos] using val
  · intro h s hs
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    have prime := ((exact_list (quantity n d)).2.2 p hp).1
    simpa [ask,scan_value p prime.pos n x 0 prime.pos] using h p hp

theorem question_count (x : Fin n→Bool) (d : ℕ) : (questions x d).length=quantity n d := by
  rw [questions,List.length_map,(exact_list _).1]

end Paper7.CircuitLanguages.Sparse
#print axioms Paper7.CircuitLanguages.Sparse.word_answers
#print axioms Paper7.CircuitLanguages.Sparse.question_count
