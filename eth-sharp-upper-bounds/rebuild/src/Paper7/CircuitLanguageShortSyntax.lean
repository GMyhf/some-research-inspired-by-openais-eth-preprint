import Paper7.CircuitLanguageShortHeader
import Paper7.CircuitLanguageUnary

/-! Equivalence of the bounded physical field grammar and the original
short-language decoder, including zero-width number fields, leading
zero digits, trailing data and malformed descriptors. -/
namespace Paper7.CircuitLanguages.Preparation.ShortSyntax
open CircuitEncoding.Code Relativized UnaryFields ShortHeader

theorem counted {B : ℕ} {s : Word} {x : Fin B→Bool} {t : Word}
    (ok : readBits B s=some (x,t)) : s.length=B+t.length := by
  induction B generalizing s t with
  | zero => simp [readBits] at ok;simp [ok.2]
  | succ B ih =>
    cases s with
    | nil => contradiction
    | cons v s =>
      rw [readBits] at ok
      cases e : readBits B s with
      | none => simp [e] at ok
      | some u =>
        rcases u with ⟨bits,tail⟩
        simp [e] at ok
        have size := ih e
        rw [←ok.2]
        simp [size];omega

theorem full_input (s : Word) : readNumber s.length s=some (FiniteThreshold.number s.get,[]) := by
  have h := readBits_ofFn s.length s.get []
  have exactBits : readBits s.length s=some (s.get,[]) := by simpa using h
  rw [readNumber,exactBits]
  rfl

theorem full_width (B : ℕ) (s : Word) (v : ℕ) :
    readNumber B s=some (v,[]) ↔ B=s.length ∧ v=FiniteThreshold.number s.get := by
  constructor
  · intro h
    have wb : B=s.length := by
      unfold readNumber at h
      cases e : readBits B s with
      | none => simp [e] at h
      | some q =>
        rcases q with ⟨f,t⟩
        simp [e] at h
        simpa [h.2] using (counted e).symm
    subst B
    rw [full_input,Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨rfl,h.1.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact full_input _

def numerical (q : Word) := FiniteThreshold.number (payload q).get
def valid (k : ℕ) (q : Word) := (padPart q).tail.isSome=true ∧ (widthPart q).tail.isSome=true ∧
  (payload q).length=(widthPart q).n ∧ numerical q≤(padPart q).n^(k+1)

theorem parsed {q w : Word} {k : ℕ} :
    Unary.decode k q=some w ↔ valid k q ∧ w=Unary.source (numerical q) := by
  let p := padPart q
  let b := widthPart q
  let u := payload q
  have outer : readUnary q=p.tail.map (fun t => (p.n,t)) := source_read q
  have inner : readUnary (rest p)=b.tail.map (fun t => (b.n,t)) := source_read (rest p)
  change Unary.decode k q=some w ↔ (p.tail.isSome=true ∧ b.tail.isSome=true ∧ u.length=b.n ∧ numerical q≤p.n^(k+1)) ∧ w=_
  cases h : p.tail with
  | none =>
    have O : readUnary q=none := by rw [outer,h];rfl
    simp [Unary.decode,O]
  | some v =>
    have O : readUnary q=some (p.n,v) := by rw [outer,h];rfl
    have restP : rest p=v := by simp [rest,h]
    rw [restP] at inner
    cases e : b.tail with
    | none =>
      have E : Fields.readNat v=none := by rw [Fields.readNat,inner,e];rfl
      simp [Unary.decode,O,E]
    | some t =>
      have restB : u=t := by change rest b=t;simp [rest,e]
      have E : Fields.readNat v=readNumber b.n u := by rw [Fields.readNat,inner,e,restB];rfl
      by_cases width : u.length=b.n
      · have hit : Fields.readNat v=some (numerical q,[]) := E.trans ((full_width ..).mpr ⟨width.symm,rfl⟩)
        by_cases guard : numerical q≤p.n^(k+1)
        · simpa [Unary.decode,O,hit,width,guard] using (eq_comm : Unary.source (numerical q)=w ↔ w=Unary.source (numerical q))
        · simp [Unary.decode,O,hit,width,guard]
      · cases hit : readNumber b.n u with
        | none => simp [Unary.decode,O,E,hit,width]
        | some a =>
          obtain ⟨n,z⟩ := a
          have nz : z≠[] := by
            intro zero;subst z
            exact width (full_width _ _ _ |>.mp hit).1.symm
          simp [Unary.decode,O,E,hit,width,nz]

end Paper7.CircuitLanguages.Preparation.ShortSyntax
#print axioms Paper7.CircuitLanguages.Preparation.ShortSyntax.parsed
