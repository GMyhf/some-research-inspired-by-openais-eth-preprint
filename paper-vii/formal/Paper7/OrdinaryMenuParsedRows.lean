import Paper7.OrdinaryMenuParsedWords

/-! Characterize every successful read of the original CNF parser by
the advertised width, literal signs, variable names, row order and exact
remaining window. This converse also covers non-minimal headers. -/
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
open CircuitEncoding.Code PermissionIndexedFile DefinitionalCNF NativeDfsControl NativeDfsControl.Files

theorem literals_back {n B k:ℕ} {bytes tail:Files.Word} {c:Clause (Fin n)}
    (ok:readLiterals n B k bytes=some (c,tail)):c.length=k ∧ bytes=literals B c++tail:=by
  induction k generalizing bytes c tail with
  | zero=>
    change some ([],bytes)=some (c,tail) at ok
    cases Option.some.inj ok
    exact ⟨rfl,rfl⟩
  | succ k ih=>
    cases bytes with
    | nil=>simp [readLiterals] at ok
    | cons sign bytes=>
      change (readNumber B bytes).bind _=some (c,tail) at ok
      obtain ⟨⟨i,after⟩,field_,go⟩:=Option.bind_eq_some_iff.mp ok
      by_cases valid:i<n
      · rw [dif_pos valid] at go
        obtain ⟨⟨rest,last⟩,next,done_⟩:=Option.bind_eq_some_iff.mp go
        change some ((⟨i,valid⟩,sign)::rest,last)=some (c,tail) at done_
        cases Option.some.inj done_
        obtain ⟨size,eq_⟩:=ih next
        change after=literals B rest++tail at eq_
        exact ⟨congrArg Nat.succ size,by rw [(number_back field_).2,eq_];simp [literals,List.append_assoc]⟩
      · rw [dif_neg valid] at go
        contradiction

theorem clauses_back {n B m:ℕ} {bytes tail:Files.Word} {F:CNF (Fin n)}
    (ok:readClauses n B m bytes=some (F,tail)):F.length=m ∧ bytes=PermissionIndexedFile.clauses B F++tail:=by
  induction m generalizing bytes F tail with
  | zero=>
    change some ([],bytes)=some (F,tail) at ok
    cases Option.some.inj ok
    exact ⟨rfl,rfl⟩
  | succ m ih=>
    change (readUnary bytes).bind _=some (F,tail) at ok
    obtain ⟨⟨k,rest⟩,arity,go⟩:=Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨c,after⟩,clause_,next⟩:=Option.bind_eq_some_iff.mp go
    obtain ⟨⟨Fs,last⟩,rows_,done_⟩:=Option.bind_eq_some_iff.mp next
    change some (c::Fs,last)=some (F,tail) at done_
    cases Option.some.inj done_
    obtain ⟨sz,all_⟩:=ih rows_
    obtain ⟨length_,one⟩:=literals_back clause_
    change rest=literals B c++after at one
    change after=PermissionIndexedFile.clauses B Fs++tail at all_
    change c.length=k at length_
    exact ⟨congrArg Nat.succ sz,by rw [unary_back arity,one,all_,←length_];simp [PermissionIndexedFile.clauses,List.append_assoc]⟩

theorem accepted {bytes tail:Files.Word} {p:Pack} (ok:PermissionIndexedFile.parse bytes=some (p,tail)):
    ∃B:ℕ,p.1<2^B ∧ p.2.length<2^B ∧ bytes=wide B p.2++tail:=by
  change (readUnary bytes).bind _=some (p,tail) at ok
  obtain ⟨⟨B,rest⟩,header,nstep⟩:=Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨n,head⟩,nv,mstep⟩:=Option.bind_eq_some_iff.mp nstep
  obtain ⟨⟨m,body⟩,mv,fstep⟩:=Option.bind_eq_some_iff.mp mstep
  obtain ⟨⟨F,last⟩,fv,done_⟩:=Option.bind_eq_some_iff.mp fstep
  change some ((⟨n,F⟩:Pack),last)=some (p,tail) at done_
  cases Option.some.inj done_
  obtain ⟨nfit,ns⟩:=number_back nv
  obtain ⟨mfit,ms⟩:=number_back mv
  obtain ⟨mcount,forms⟩:=clauses_back fv
  change rest=field B n++head at ns
  change head=field B m++body at ms
  change body=PermissionIndexedFile.clauses B F++tail at forms
  change F.length=m at mcount
  refine ⟨B,nfit,mcount ▸ mfit,?_⟩
  rw [unary_back header,ns,ms,forms,←mcount]
  simp [wide,List.append_assoc]

#print axioms clauses_back
#print axioms accepted
end Paper7.OrdinaryMenuPublic.LiteralFiles.ParsedCNF
