import Paper7.CircuitWilliamsHardwire

/-! The witness-bit language in the E^NP route selects one common
accepting string. Exactly one prefix-viability question is issued at
each position. The unsigned finite circuit never chooses separate,
potentially incompatible witnesses at three literal addresses. -/
namespace Paper7.CircuitWilliams.LexPrefix

abbrev Word:=List Bool
def Viable (valid:Word→Prop) (total:ℕ) (pre:Word):Prop:=
  ∃suffix:Word,pre.length+suffix.length=total ∧ valid (pre++suffix)
def question (pre:Word):Word:=pre++[false]
def bit (Q:Word→Bool) (pre:Word):Bool:=!(Q (question pre))

def finish (Q:Word→Bool):(n:ℕ)→Word→Word
  | 0,_=>[]
  | n+1,p=>let b:=bit Q p;b::finish Q n (p++[b])
def queries (Q:Word→Bool):(n:ℕ)→Word→List Word
  | 0,_=>[]
  | n+1,p=>question p::queries Q n (p++[bit Q p])

theorem sizes (Q:Word→Bool) (n:ℕ) (p:Word):
    (finish Q n p).length=n ∧ (queries Q n p).length=n ∧
    ∀z∈queries Q n p,z.length≤p.length+n:=by
  induction n generalizing p with
  | zero=>simp [finish,queries]
  | succ n ih=>
    let b:=bit Q p
    obtain ⟨a,c,h⟩:=ih (p++[b])
    refine ⟨by change (b::finish Q n (p++[b])).length=n+1;rw [List.length_cons,a],
      by change (question p::queries Q n (p++[b])).length=n+1;rw [List.length_cons,c],?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with hz|hz
    · subst z;simp [question]
    · have hi:=h z hz;simp only [List.length_append,List.length_singleton] at hi;omega

theorem child {P:Word→Prop} {N n:ℕ} {p:Word} (len:p.length+(n+1)=N)
    (ok:Viable P N p):Viable P N (p++[false]) ∨ Viable P N (p++[true]):=by
  obtain ⟨u,L,h⟩:=ok
  cases u with
  | nil=>simp only [List.length_nil,Nat.add_zero] at L;omega
  | cons b u=>
    have yes:Viable P N (p++[b]):=by
      refine ⟨u,?_,by simpa only [List.append_assoc,List.singleton_append] using h⟩
      simp only [List.length_cons] at L
      simp only [List.length_append,List.length_singleton]
      omega
    cases b with
    | false=>exact .inl yes
    | true=>exact .inr yes

theorem selected {P:Word→Prop} {Q:Word→Bool} {N:ℕ} (answers:∀p,Q p=true↔Viable P N p)
    (n:ℕ) (p:Word) (len:p.length+n=N) (ok:Viable P N p):
    P (p++finish Q n p) ∧
    ∀u:Word,u.length=n→P (p++u)→
      finish Q n p=u ∨ List.Lex (fun l r:Bool=>l=false ∧ r=true) (finish Q n p) u:=by
  induction n generalizing p with
  | zero=>
    obtain ⟨u,hu,yes⟩:=ok
    have empty:u=[]:=List.length_eq_zero_iff.mp (by omega)
    subst u
    refine ⟨by simpa only [finish] using yes,?_⟩
    intro u size _;exact .inl (List.length_eq_zero_iff.mp size).symm
  | succ n ih=>
    let b:=bit Q p
    have next:Viable P N (p++[b]):=by
      rcases child len ok with left|right
      · have chose:Q (question p)=true:=(answers _).2 left
        simpa only [b,bit,chose,Bool.not_true] using left
      · by_cases available:Viable P N (p++[false])
        · have chose:Q (question p)=true:=(answers _).2 available
          simpa only [b,bit,chose,Bool.not_true] using available
        · have no:Q (question p)=false:=Bool.eq_false_iff.mpr (fun h=>available ((answers _).1 h))
          simpa only [b,bit,no,Bool.not_false] using right
    have sizes_:(p++[b]).length+n=N:=by simp only [List.length_append,List.length_singleton];omega
    obtain ⟨yes,minimum⟩:=ih (p++[b]) sizes_ next
    refine ⟨by simpa only [finish,List.append_assoc,List.singleton_append,b] using yes,?_⟩
    intro u size valid
    cases u with
    | nil=>simp only [List.length_nil] at size;omega
    | cons t u=>
      have lenU:u.length=n:=by simp only [List.length_cons] at size;omega
      by_cases same:t=b
      · subst t
        obtain eq|lt:=minimum u lenU (by simpa only [List.append_assoc,List.singleton_append] using valid)
        · exact .inl (congrArg (List.cons b) eq)
        · exact .inr (List.Lex.cons lt)
      · have ord:b=false ∧ t=true:=by
          cases t with
          | false=>
            have viable:Viable P N (p++[false]):=⟨u,by simp only [List.length_append,List.length_singleton];omega,
              by simpa only [List.append_assoc,List.singleton_append] using valid⟩
            have yesQ:Q (question p)=true:=(answers _).2 viable
            exact False.elim (same (by simp [b,bit,yesQ]))
          | true=>
            exact ⟨Bool.eq_false_iff.mpr (fun h=>same h.symm),rfl⟩
        exact .inr (List.Lex.rel ord)

end Paper7.CircuitWilliams.LexPrefix
#print axioms Paper7.CircuitWilliams.LexPrefix.selected
