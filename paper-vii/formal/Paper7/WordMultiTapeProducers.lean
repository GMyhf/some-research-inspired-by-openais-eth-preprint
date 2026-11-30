import Paper7.WordMultiTapePropagation

/-! Every noninput field has a concrete enabled writer in the original
rectangular program, and all its input names belong to earlier time levels. -/
namespace Paper7.WordSimulation.MultiTape.Rules
open DNNF.OrdinaryFile.Writer
variable {X : Type} {m u q k B N T O : ℕ}

deriving instance DecidableEq for Var

def level : Var m q k B N T O→ℕ
  | .input _=>0
  | .frame t _=>3*t.val+1
  | .symbol t _=>3*t.val+2
  | .action t _=>3*t.val+3
  | .output _=>3*T+2

def seeds (x : Fin m→Bool) : Contents (Var m q k B N T O)
  | .input i=>some (x i) | _=>none

theorem inLoop {n : ℕ} (f : Fin n→List X) (i : Fin n) {r : X} (h : r∈f i) : r∈loop n f :=
  List.mem_flatMap.mpr ⟨i,List.mem_finRange _,h⟩

theorem inEach {J : Type} {n : ℕ} (e : J≃Fin n) (f : J→List X) (j : J) {r : X} (h : r∈f j) : r∈each e f :=
  inLoop _ (e j) (by simpa using h)

theorem key_lower (p : Query q k B) (t : Fin T) :
    level ((clockPort (m := m) (N := N) (O := O) t).key p) < 3*t.val+3 := by
  cases p <;> simp [Ports.key,clockPort,level]

theorem guards_lower (t : Fin T) (a : Fin (2^(q+k*B))) :
    ∀l∈keyGuard (clockPort (m := m) (N := N) (O := O) t) a,level l.1<3*t.val+3 := by
  intro l h
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  exact key_lower _ _

theorem all_produced (M : Machine q k B) (S : Start m u q k B) (T : ℕ)
    (port : Fin O→Window q k B (windowSize u T)) (x : Fin m→Bool) :
    ∀j,Produced (seeds x) (program M S T port) (actual M S T port x) level j := by
  let N := windowSize u T
  let C := fun i=>run M (initial S x) i
  let o := -(T:ℤ)
  let v := actual M S T port x
  have ca (t : Fin T) (r : Rule (Var m q k B N T O)) (h : r∈clockRules M (clockPort t)) : r∈program M S T port :=
    List.mem_append_left _ (List.mem_append_right _ (inLoop _ t h))
  intro j
  cases j with
  | input i=>exact Or.inl rfl
  | output i=>
    apply Or.inr
    refine ⟨_,List.mem_append_right _ (inLoop _ i List.mem_cons_self),rfl,by simp [Enables],?_⟩
    simp [Dependencies,level]
  | symbol t p=>
    obtain ⟨j,h⟩:=p
    obtain ⟨i,src⟩:=window_visible M S x t T t.isLt.le j
    apply Or.inr
    let P : Ports (Var m q k B N T O) q k B N := clockPort t
    let r : Rule _ := ⟨[(P.old (.inr (.inl (j,i))),true)],P.read (j,h),.inl (P.old (.inr (.inr ((j,i),h))))⟩
    have mem : r∈readRules P := inLoop _ j (inLoop _ i (inLoop _ h List.mem_cons_self))
    refine ⟨r,ca t _ (by change r∈clockRules M P; simp [clockRules,mem]),rfl,?_,?_⟩
    · simpa [r,Enables,P,clockPort,actual,pins] using src
    · simp [r,Dependencies,P,clockPort,level]
  | action t z=>
    let P : Ports (Var m q k B N T O) q k B N := clockPort t
    let a := code (v ∘ P.key)
    let r : Rule _ := ⟨keyGuard P a,P.command z,.inr (actionBits (result M a) z)⟩
    have mem : r∈commandRules M P := inLoop _ a (inEach _ _ z List.mem_cons_self)
    exact Or.inr ⟨r,ca t _ (by change r∈clockRules M P; simp [clockRules,mem]),rfl,(key_ok P v a).mpr rfl,⟨guards_lower t a,trivial⟩⟩
  | frame t z=>
    refine Fin.cases ?first (fun i=>?later) t
    case first =>
      apply Or.inr
      let r : Rule (Var m q k B N T O) := ⟨[],.frame 0 z,seedWire (initialRef S o z)⟩
      have mem : r∈initRules S N T O := inEach _ _ z List.mem_cons_self
      refine ⟨r,List.mem_append_left _ (List.mem_append_left _ mem),rfl,by simp [r,Enables],?_⟩
      cases h : initialRef S o z <;> simp [r,Dependencies,h,seedWire,level]
    case later =>
      let P : Ports (Var m q k B N T O) q k B N := clockPort i
      rcases z with h|⟨j,b⟩|⟨⟨j,b⟩,h⟩
      · let r : Rule _ := ⟨[],P.new (.inl h),.inl (P.command (.inl (.inl h)))⟩
        have mem : r∈controlRules P := inLoop _ h List.mem_cons_self
        exact Or.inr ⟨r,ca i _ (by change r∈clockRules M P; simp [clockRules,mem]),rfl,by simp [r,Enables],by simp [r,Dependencies,P,clockPort,level];omega⟩
      · obtain ⟨old,src⟩ := window_visible M S x i T i.isLt.le j
        let d := (result M (code (read (C i.val)))).move j
        let r : Rule _ := ⟨[(P.old (.inr (.inl (j,old))),true),(P.command (.inr (j,d)),true)],
          P.new (.inr (.inl (j,b))),.inr (decide ((old.val:ℤ)+displacement d=b.val))⟩
        have mem : r∈headRules P := inLoop _ j (inLoop _ old (inLoop _ d (inLoop _ b List.mem_cons_self)))
        refine Or.inr ⟨r,ca i _ (by change r∈clockRules M P; simp [clockRules,mem]),rfl,?_,?_⟩
        · simp [r,Enables,P,clockPort,actual,pins,actionBits,d,C,src]
        · simp [r,Dependencies,P,clockPort,level];omega
      · let g := P.old (.inr (.inl (j,b)))
        let target := P.new (.inr (.inr ((j,b),h)))
        by_cases at_ : (C i.val).head j=position o b
        · let r : Rule _ := ⟨[(g,true)],target,.inl (P.command (.inl (.inr (j,h))))⟩
          have mem : r∈dataRules P := inLoop _ j (inLoop _ b (inLoop _ h List.mem_cons_self))
          refine Or.inr ⟨r,ca i _ (by change r∈clockRules M P; simp [clockRules,mem]),rfl,?_,?_⟩
          · exact fun l hh=>by obtain rfl:=List.mem_singleton.mp hh;exact decide_eq_true at_
          · simp [r,g,Dependencies,P,clockPort,level];omega
        · let r : Rule _ := ⟨[(g,false)],target,.inl (P.old (.inr (.inr ((j,b),h))))⟩
          have mem : r∈dataRules P := inLoop _ j (inLoop _ b (inLoop _ h (List.mem_cons_of_mem _ List.mem_cons_self)))
          refine Or.inr ⟨r,ca i _ (by change r∈clockRules M P; simp [clockRules,mem]),rfl,?_,?_⟩
          · exact fun l hh=>by obtain rfl:=List.mem_singleton.mp hh;exact decide_eq_false at_
          · simp [r,g,Dependencies,P,clockPort,level]

theorem generate_witness (M : Machine q k B) (S : Start m u q k B) (T : ℕ)
    (port : Fin O→Window q k B (windowSize u T)) (x : Fin m→Bool) :
    rounds (seeds x) (program M S T port) (3*T+3)=fun j=>some (actual M S T port x j) := by
  let v := actual M S T port x
  have src : Sound (seeds x) v := by
    intro i b hi
    cases i <;> simp only [seeds,Option.some.injEq,reduceCtorEq] at hi
    exact hi
  have h := fill (seeds x) (program M S T port) v level src ((compiled ..).mp ((exact_program ..).mpr rfl)) (all_produced M S T port x) (3*T+3)
  funext i
  apply h
  cases i <;> simp [level] <;> omega

end Paper7.WordSimulation.MultiTape.Rules
#print axioms Paper7.WordSimulation.MultiTape.Rules.generate_witness
