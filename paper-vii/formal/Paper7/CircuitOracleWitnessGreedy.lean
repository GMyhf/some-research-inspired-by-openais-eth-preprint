import Paper7.CircuitOracleWitnessRestrictions

namespace Paper7.CircuitLanguages.Relativized.WitnessSearch
open Gates

def controls (s : Word) (i : Fin w):=s[i.val]?
def Extends (s : Word) (x : Fin w→Bool):Prop:=∀i : Fin w,∀b,s[i.val]?=some b→x i=b
def Feasible (c : Circuit w) (A : Word→Bool) (s : Word):Prop:=∃x,c.value A x=true ∧ Extends s x
def address (e : ℕ→ℕ) (c : Circuit w) (s : Word):=
  derived (CircuitScheme.pad e) (CircuitScheme.Item.word ⟨w,restricted c (controls s),none⟩)

theorem extension (s : Word) (x : Fin w→Bool):(∀i,allows (controls s i) (x i)=true)↔Extends s x:=by
  constructor
  · intro good i b eq
    have h:=good i;rw [controls,eq] at h;exact of_decide_eq_true h
  · intro good i;cases h:s[i.val]? with
    | none=>rw [controls,h];rfl
    | some b=>rw [controls,h];exact decide_eq_true (good i b h)

theorem asked (e : ℕ→ℕ) (r : Raw→Bool) (c : Circuit w) (s : Word):
    let A:=(CircuitScheme.scheme e).oracle r;A (address e c s)=true↔Feasible c A s:=by
  let C:=restricted c (controls s)
  let A:=(CircuitScheme.scheme e).oracle r
  have normalized:w≤(File.write C).length:=(show w≤C.gates by rw [show C.gates=_ from gates c (controls s)];omega).trans (File.count_fit C)
  have ans:=CircuitScheme.original e r ⟨w,C,none⟩ normalized
  change A (address e c s)=true↔_
  rw [show A (address e c s)=_ from ans]
  simp only [Payload.select,bne_iff_ne,←Nat.pos_iff_ne_zero,Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨x,good⟩⟩,_⟩
    obtain ⟨yes,match_⟩:=(value c _ A x).mp good
    exact ⟨x,yes,(extension s x).mp match_⟩
  · rintro ⟨x,yes,match_⟩
    exact ⟨⟨⟨x,(value c _ A x).mpr ⟨yes,(extension s x).mpr match_⟩⟩⟩,inferInstance⟩

theorem extend (s : Word) (x : Fin w→Bool) (ok:Extends s x) (short:s.length<w):
    Extends (s++[x ⟨s.length,short⟩]) x:=by
  intro i b found
  by_cases early:i.val<s.length
  · rw [List.getElem?_append_left early] at found;exact ok i b found
  · rw [List.getElem?_append_right (by omega)] at found
    by_cases hit:i.val=s.length
    · have eq:i=⟨s.length,short⟩:=Fin.ext hit
      simpa only [hit,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq,←eq] using found
    · have index:1 ≤ i.val-s.length:=by omega
      rw [List.getElem?_eq_none (by simpa only [List.length_singleton] using index)] at found
      contradiction

def choose (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (s : Word):=!A (address e c (s++[false]))
def greedy (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w):ℕ→Word
  | 0=>[] | n+1=>let p:=greedy e A c n;p++[choose e A c p]

theorem length (e : ℕ→ℕ) (A : Word→Bool) (c : Circuit w) (n : ℕ):(greedy e A c n).length=n:=by
  induction n with | zero=>rfl | succ n ih=>simp only [greedy,List.length_append,List.length_singleton,ih]

theorem preserves (e : ℕ→ℕ) (r : Raw→Bool) (c : Circuit w) (s : Word) (short:s.length<w):
    let A:=(CircuitScheme.scheme e).oracle r;Feasible c A s→Feasible c A (s++[choose e A c s]):=by
  let A:=(CircuitScheme.scheme e).oracle r
  change Feasible c A s→Feasible c A (s++[choose e A c s])
  intro feasible
  cases known:A (address e c (s++[false])) with
  | true=>rw [choose,known];exact (asked e r c (s++[false])).mp known
  | false=>
    have empty:¬Feasible c A (s++[false]):=fun h=>Bool.false_ne_true (known.symm.trans ((asked e r c _).mpr h))
    obtain ⟨x,yes,ok⟩:=feasible
    have step_:=extend s x ok short
    cases next:x ⟨s.length,short⟩ with
    | false=>rw [next] at step_;exact False.elim (empty ⟨x,yes,step_⟩)
    | true=>rw [next] at step_;rw [choose,known];exact ⟨x,yes,step_⟩

theorem recovered (e : ℕ→ℕ) (r : Raw→Bool) (c : Circuit w) (yes:∃x,c.value ((CircuitScheme.scheme e).oracle r) x=true):
    let A:=(CircuitScheme.scheme e).oracle r;∃x,c.value A x=true ∧ List.ofFn x=greedy e A c w:=by
  let A:=(CircuitScheme.scheme e).oracle r
  have invariant (n : ℕ) (fit:n≤w):Feasible c A (greedy e A c n):=by
    induction n with
    | zero=>obtain ⟨x,h⟩:=yes;exact ⟨x,h,fun i b z=>by simp [greedy] at z⟩
    | succ n ih=>exact preserves e r c _ (by rw [length];omega) (ih (by omega))
  obtain ⟨x,h,match_⟩:=invariant w le_rfl
  refine ⟨x,h,?_⟩
  apply List.ext_getElem
  · simp only [List.length_ofFn,length]
  · intro i li hi
    let j:Fin w:=⟨i,by simpa only [List.length_ofFn] using li⟩
    rw [List.getElem_ofFn]
    exact match_ j _ (List.getElem?_eq_getElem hi)

end Paper7.CircuitLanguages.Relativized.WitnessSearch
#print axioms Paper7.CircuitLanguages.Relativized.WitnessSearch.recovered


