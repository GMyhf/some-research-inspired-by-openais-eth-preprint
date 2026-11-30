import Paper7.CircuitLanguageRoot
import Paper7.CircuitSparseQuerySize

/-! Actual positive/invalid unary descriptions and their decoder. The
guard polynomially bounds the original output relative to every
description that is accepted, before that output is materialized. -/

namespace Paper7.CircuitLanguages.Unary
open Fields ReductionLanguages CircuitEncoding.Code

def source (n : ℕ) := List.replicate n true

def encode (k n : ℕ) := unary (root k n)++natField n

def decode (k : ℕ) (s : List Bool) : Option (List Bool) := do
  let (d,t) ← readUnary s
  let (n,t) ← readNat t
  if t.isEmpty && decide (n≤d^(k+1)) then return source n else none

theorem read_empty (n : ℕ) : readNat (natField n)=some (n,[]) := by simpa using Fields.read_field n []

theorem restores (k n : ℕ) : decode k (encode k n)=some (source n) := by
  simp [decode,encode,Fields.read_unary,read_empty,(minima k n).1]

theorem unary_read_bound (s t : List Bool) (d : ℕ) (ok : readUnary s=some (d,t)) : d≤s.length := by
  induction s generalizing d with
  | nil => contradiction
  | cons b s ih =>
    cases b with
    | false => simp [readUnary] at ok; simp [←ok.1]
    | true =>
      cases e : readUnary s with
      | none => simp [readUnary,e] at ok
      | some v =>
        simp [readUnary,e] at ok
        obtain ⟨u,tail⟩ := v
        obtain ⟨rfl,rfl⟩ := ok
        simpa using Nat.succ_le_succ (ih u e)

theorem output_length (k : ℕ) (s out : List Bool) (yes : decode k s=some out) :
    out.length≤s.length^(k+1) := by
  unfold decode at yes
  cases e : readUnary s with
  | none => simp [e] at yes
  | some v =>
    obtain ⟨d,t⟩ := v
    cases q : readNat t with
    | none => simp [e,q] at yes
    | some v =>
      obtain ⟨n,u⟩ := v
      simp [e,q] at yes
      obtain ⟨⟨_,guard⟩,rfl⟩ := yes
      simpa [source] using guard.trans (Nat.pow_le_pow_left (unary_read_bound s t d e) (k+1))

theorem short (k n : ℕ) : (encode k n).length≤(2*k+3)*root k n+4 := by
  have wh := Sparse.length_from_padding (k+1) n (root k n) (minima k n).1
  simp only [encode,Fields.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil,field_size]
  nlinarith

def language (L : Language) (k : ℕ) (z : Input) : Prop := ∃s,decode k (bits z)=some s ∧ L (word s)

def run (solver : Input→Bool) (k : ℕ) (x : Input) :=
  (bits x).all id && solver (word (encode k x.1))

theorem exact (L : Language) (unaryL : ∀x,L x→bits x=source x.1)
    (k : ℕ) (solver : Input→Bool) (good : ∀z,solver z=true ↔ language L k z) (x : Input) :
    run solver k x=true ↔ L x := by
  have test : (bits x).all id=true ↔ bits x=source x.1 := by
    obtain ⟨n,x⟩ := x
    simp only [bits,source,List.all_eq_true,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,id_eq]
    constructor
    · intro v
      exact List.ext_getElem (by simp) (by intro i h h'; simpa using v ⟨i,by simpa using h⟩)
    · intro e i
      have hit := congrArg (fun s : List Bool => s[i.val]?) e
      simpa [i.isLt] using hit
  rw [run,Bool.and_eq_true,test,good]
  simp only [language,bits_word,restores,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨e,yes⟩
    rwa [←e,word_bits] at yes
  · intro yes
    have e := unaryL x yes
    exact ⟨e,by rwa [←e,word_bits]⟩

end Paper7.CircuitLanguages.Unary
#print axioms Paper7.CircuitLanguages.Unary.restores
#print axioms Paper7.CircuitLanguages.Unary.exact
