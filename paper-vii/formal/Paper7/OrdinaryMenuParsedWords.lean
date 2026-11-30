import Paper7.OrdinaryMenuParsedCNF

/-! Recover the exact two successive input windows consumed by each
original unary or binary read. The full width and trailing bytes remain
available even for non-minimal binary fields. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open CircuitEncoding.Code NativeDfsControl NativeDfsControl.Files FiniteThreshold

theorem unary_back {bytes:Files.Word} {B:ℕ} {tail:Files.Word} (ok:readUnary bytes=some (B,tail)):
    bytes=List.replicate B true++false::tail:=by
  induction bytes generalizing B tail with
  | nil=>simp [readUnary] at ok
  | cons b bytes ih=>
    cases b with
    | false=>
      change some (0,bytes)=some (B,tail) at ok
      cases Option.some.inj ok
      rfl
    | true=>
      change (readUnary bytes).bind _=some (B,tail) at ok
      obtain ⟨⟨k,rest⟩,read,done_⟩:=Option.bind_eq_some_iff.mp ok
      change some (k+1,rest)=some (B,tail) at done_
      cases Option.some.inj done_
      rw [ih read,List.replicate_succ,List.cons_append]

theorem bits_back {B:ℕ} {bytes:Files.Word} {x:Fin B→Bool} {tail:Files.Word}
    (ok:readBits B bytes=some (x,tail)):bytes=List.ofFn x++tail:=by
  induction B generalizing bytes tail with
  | zero=>
    change some (Fin.elim0,bytes)=some (x,tail) at ok
    cases Option.some.inj ok
    rfl
  | succ B ih=>
    cases bytes with
    | nil=>simp [readBits] at ok
    | cons b bytes=>
      change (readBits B bytes).bind _=some (x,tail) at ok
      obtain ⟨⟨y,rest⟩,read,done_⟩:=Option.bind_eq_some_iff.mp ok
      change some (Fin.cons b y,rest)=some (x,tail) at done_
      cases Option.some.inj done_
      rw [ih read,List.ofFn_cons,List.cons_append]

theorem number_back {B n:ℕ} {bytes tail:Files.Word}
    (ok:readNumber B bytes=some (n,tail)):n<2^B ∧ bytes=field B n++tail:=by
  change (readBits B bytes).bind _=some (n,tail) at ok
  obtain ⟨⟨x,rest⟩,read,done_⟩:=Option.bind_eq_some_iff.mp ok
  change some (number x,rest)=some (n,tail) at done_
  cases Option.some.inj done_
  have bound:=number_lt x
  have ident:digits B (number x)=x:=number_injective B (number_digits B _ bound)
  exact ⟨bound,by rw [bits_back read,field,ident]⟩

#print axioms unary_back
#print axioms number_back
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
