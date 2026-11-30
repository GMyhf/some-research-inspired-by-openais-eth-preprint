import SharpFlowerPosition

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativePhysicalSlots.Stream
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat
open Paper7.PermissionBareRecordRelation Paper7.NativeBinary
open Paper7.CircuitLanguages Paper7.ReductionLanguages

structure DigitRequest where
  code : ℕ
  slots : ℕ
  lit : ℕ
  fit : lit < slots+1

def DigitRequest.input (a : DigitRequest) : Word :=
  pair (tally a.code) (pair (tally a.slots) (tally a.lit))

private def dcode : Term 3 := .var 0
private def base : Term 3 := (Term.var 1).plus (.constant 1)
private def dlit : Term 3 := .var 2

private def digitPower (x : Term d) : ℕ → Term d
  | 0=>.constant 1
  | n+1 => (digitPower x n).times x

private theorem digit_power_eval (x : Term d) (v : Fin d → ℕ) (j : ℕ) :
    (digitPower x j).eval v = x.eval v ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [digitPower,Term.times_value,ih,pow_succ]

private def atDigit (j : ℕ) : Rel 3 :=
  let w := digitPower base j
  let w' := w.times base
  .ex (dcode.plus (.constant 1)) (.ex w.up (.pure_ (.eq
    (((index.up.times w'.up.up).plus (dlit.up.up.times w.up.up)).plus index)
    dcode.up.up)))

private theorem equation_digit (z b w i : ℕ) (hw : 0<w) (hi : i<b) :
    (∃ q<z+1, ∃ l<w, q*(w*b)+i*w+l=z) ↔ (z/w)%b=i := by
  constructor
  · rintro ⟨q,_,l,hl,rfl⟩
    rw [show q*(w*b)+i*w+l=w*(q*b+i)+l by ring, Nat.mul_add_div hw,
      Nat.div_eq_of_lt hl,Nat.add_zero,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hi]
  · intro h
    refine ⟨z/w/b, Nat.lt_succ_of_le ((Nat.div_le_self ..).trans (Nat.div_le_self ..)),
      z%w,Nat.mod_lt _ hw,?_⟩
    have hd := Nat.div_add_mod (z/w) b
    rw [h] at hd
    calc
      _ = w*(b*(z/w/b)+i)+z%w := by ring
      _ = z := by rw [hd,Nat.div_add_mod]

private def vals (a : DigitRequest) : Fin 3 → ℕ := ![a.code,a.slots,a.lit]

private theorem digit_holds (a : DigitRequest) (j : ℕ) (m : ℤ → Bool) (cap : ℕ) :
    (atDigit j).holds (vals a) m cap ↔
      (a.code / (a.slots+1)^j) % (a.slots+1)=a.lit := by
  have he := equation_digit a.code (a.slots+1) ((a.slots+1)^j) a.lit
    (Nat.pow_pos (Nat.succ_pos _)) a.fit
  simp only [atDigit, Rel.holds, Public.Test.holds, Term.plus, Term.eval, Bin.eval, Term.times_value, Term.lifted, index_value, digit_power_eval]
  exact he
private def digitPlan (j : ℕ) : Plan 3 := switch (atDigit j) (literal [true]) (literal [false])

/-- Real ordinary test of one queried radix digit, using bounded actual
search through quotient/remainder witnesses. No decoded digit occurs
on the input wire. The public digit coordinate is fixed. -/
theorem actual_digit_test (j : ℕ) :
    Prints DigitRequest.input
      (fun a => [decide ((a.code/(a.slots+1)^j)%(a.slots+1)=a.lit)]) := by
  classical
  let s := DigitRequest.input
  have c : Prints s (fun a => tally a.code) := fst_ _ _
  have t : Prints s (fun a => pair (tally a.slots) (tally a.lit)) := snd_ _ _
  have f (i : Fin 3) : Prints s (fun a=> tally (vals a i)) := by
    fin_cases i
    · exact c
    · exact t.first
    · exact t.second
  have req := Files.frame s (by decide : 3≤252) vals (fun _ => []) f (constant s [])
  obtain ⟨D,o,g,A,e,run_,out⟩ := physical (by decide : 3≤252)
    (.empty : Family 3) (digitPlan j) (.constant 1) (.constant 0)
  apply req.raw run_
  intro a
  apply (out (vals a) [] (by decide : 0<1)).trans
  simp only [Family.rows,rows,digitPlan,switch_,literal_]
  rw [if_congr (digit_holds a j _ _) rfl rfl]
  by_cases yes:(a.code/(a.slots+1)^j)%(a.slots+1)=a.lit <;> simp [yes]

private def someDigit : ℕ → Rel 3
  | 0 => fixed false
  | k+1 => .or (someDigit k) (atDigit k)

private theorem some_holds (a : DigitRequest) (k : ℕ) (m : ℤ → Bool) (cap : ℕ) :
    (someDigit k).holds (vals a) m cap ↔
      ∃ j<k, (a.code/(a.slots+1)^j)%(a.slots+1)=a.lit := by
  induction k with
  | zero => simp [someDigit,fixed_]
  | succ k ih =>
    rw [someDigit,Rel.holds,ih,digit_holds]
    constructor
    · rintro (⟨j,h,hj⟩ | h)
      · exact ⟨j,by omega,hj⟩
      · exact ⟨k,by omega,h⟩
    · rintro ⟨j,h,hj⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with low | rfl
      · exact Or.inl ⟨j,low,hj⟩
      · exact Or.inr hj

structure HeartRequest where
  code : ℕ
  slots : ℕ

def HeartRequest.input (a : HeartRequest) : Word := pair (tally a.code) (tally a.slots)

private def heartDim (a : HeartRequest) : Fin 2 → ℕ := ![a.code,a.slots]
private def boundTerm : Term 2 := .var 1
private def heartPlan (k : ℕ) : Plan 2 := times boundTerm (put (someDigit k))

def heart (k : ℕ) (a : HeartRequest) : Finset (Fin a.slots) :=
  Finset.univ.filter (fun i => ∃ j : Fin k,
    (a.code/(a.slots+1)^j.val)%(a.slots+1)=i.val)

private theorem heart_eval (k : ℕ) (a : HeartRequest) :
    text_ (a.slots+1) (memory []) 0 (heartPlan k) (heartDim a) = bits (heart k a) := by
  classical
  unfold heartPlan
  rw [repeat_ _ _ _ _ _ _ (show boundTerm.eval (heartDim a)≤a.slots+1 from Nat.le_succ _)]
  have point (i : ℕ) (h : i<a.slots) :
      text_ (a.slots+1) (memory []) 0 (put (someDigit k)) (extend (heartDim a) i) =
        [decide ((⟨i,h⟩ : Fin a.slots) ∈ heart k a)] := by
    rw [one_]
    have dim : extend (heartDim a) i = vals ⟨a.code,a.slots,i,by omega⟩ := by
      funext j
      fin_cases j <;> rfl
    rw [dim]
    apply congrArg (fun b : Bool=>[b])
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [some_holds]
    simp only [heart,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj,eq⟩
      exact ⟨⟨j,hj⟩,eq⟩
    · rintro ⟨j,eq⟩
      exact ⟨j,j.isLt,eq⟩
  let pick (i : ℕ) : Bool := if h : i<a.slots then decide ((⟨i,h⟩ : Fin a.slots) ∈ heart k a) else false
  have scan : ((List.range a.slots).flatMap (fun i=>
      text_ (a.slots+1) (memory []) 0 (put (someDigit k)) (extend (heartDim a) i))) =
        ((List.range a.slots).flatMap (fun i=>[pick i])) := by
    apply List.flatMap_congr
    intro i hi
    have small := List.mem_range.mp hi
    simpa only [pick,dif_pos small] using point i small
  change ((List.range a.slots).flatMap _) = _
  rw [scan,←List.map_eq_flatMap]
  apply List.ext_getElem
  · simp [bits]
  · intro i h₁ h₂
    have small : i<a.slots := by simpa [bits] using h₂
    simp [pick,bits,small]

/-- Real complete mask printer over every literal slot. The final
radix digit is the empty sentinel and is never printed as a slot. -/
theorem actual_heart_mask (k : ℕ) : Prints HeartRequest.input (fun a=>bits (heart k a)) := by
  let s := HeartRequest.input
  have f (i : Fin 2) : Prints s (fun a=>tally (heartDim a i)) := by
    fin_cases i
    · exact fst_ _ _
    · exact snd_ _ _
  have req := Files.frame s (by decide : 2≤252) heartDim (fun _ => []) f (constant s [])
  let bound := boundTerm.plus (.constant 1)
  obtain ⟨D,o,g,A,e,run_,out⟩ := physical (by decide : 2≤252)
    (.empty : Family 2) (heartPlan k) bound (.constant 0)
  apply req.raw run_
  intro a
  exact (out (heartDim a) [] (Nat.succ_pos _)).trans (heart_eval k a)

#print axioms actual_heart_mask#print axioms actual_digit_test
end ETHSharpOuter.SparseDfs.Flower





