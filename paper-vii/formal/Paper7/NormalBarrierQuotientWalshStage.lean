import Paper7.NormalBarrierQuotientWalshSweep

/-! Direct sum-and-difference pass on the original two contiguous halves.
Each word pair is read forwards, rewound, and read forwards once more. -/
namespace Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct
open WordSimulation.MultiTape WordSimulation.MultiTape.Streaming

def boundary (x : Digit) : Bool := x.elim true (·.1)

private theorem begin_word (side : Bool) (m : Mode) (p q : ℤ) (old : List Digit)
    (f g : ℤ → Digit) (a b : Bool) (l : f p = some (true,a)) (r : g q = some (true,b)) :
    let c : Column := ⟨true,a,b⟩
    let source : State := if side then ⟨.back,m⟩ else forward true m
    Runs prog f g ⟨source,p,q,old⟩ 1
      ⟨forward side (advance_ m c),p+1,q+1,old++[outBit side m c]⟩ := by
  dsimp only
  have step_ := single prog f g
    (⟨if side then ⟨.back,m⟩ else forward true m,p,q,old⟩ : Streaming.State State Digit)
  cases side <;> simpa [next,prog,transition,forward,l,r,emit_,displacement] using step_

private theorem turn (m : Mode) (p q : ℤ) (old : List Digit) (f g : ℤ → Digit)
    (stop_ : boundary (g q) = true) :
    Runs prog f g ⟨forward false m,p,q,old⟩ 1 ⟨⟨.back,m⟩,p-1,q-1,old⟩ := by
  have step_ := single prog f g (⟨forward false m,p,q,old⟩ : Streaming.State State Digit)
  cases hg : g q with
  | none =>
    cases hf : f p <;> simpa [next,prog,transition,forward,hf,hg,rewind,displacement,sub_eq_add_neg] using step_
  | some v =>
    rcases v with ⟨s,b⟩
    have hs : s = true := by simpa [boundary,hg] using stop_
    subst s
    cases hf : f p <;> simpa [next,prog,transition,forward,hf,hg,rewind,displacement,sub_eq_add_neg] using step_

private theorem start_false (w x y : ℕ) (i : Fin w) :
    ((word w x y false)[i.val]'(by rw [word_length]; exact i.isLt)).start = false := by
  induction w generalizing x y with
  | zero => exact Fin.elim0 i
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (x/2) (y/2) j

theorem pair_pass (n : ℕ) (x y : FinitePrecision.Word (n+1))
    (f g : ℤ → Digit) (p q : ℤ) (m : Mode) (old : List Digit)
    (L : ∀ i : Fin (n+1), f (p+i.val) =
      left ((word (n+1) x.val y.val true)[i.val]'(by rw [word_length]; exact i.isLt)))
    (R : ∀ i : Fin (n+1), g (q+i.val) =
      right ((word (n+1) x.val y.val true)[i.val]'(by rw [word_length]; exact i.isLt)))
    (edge : boundary (g (q+(n+1:ℕ))) = true) :
    ∃ m' : Mode, Runs prog f g ⟨forward true m,p,q,old⟩ (3*(n+1))
      ⟨forward true m',p+(n+1:ℕ),q+(n+1:ℕ),
       old++Interleave.tag true (NativeBinary.encode (n+1) (x+y))++
         Interleave.tag true (NativeBinary.encode (n+1) (x-y))⟩ := by
  let a := decide (x.val%2=1)
  let b := decide (y.val%2=1)
  let c : Column := ⟨true,a,b⟩
  let cs := word n (x.val/2) (y.val/2) false
  have lh : f p = some (true,a) := by simpa [word,left,a] using L 0
  have rh : g q = some (true,b) := by simpa [word,right,b] using R 0
  have lt (i : Fin n) : f (p+1+i.val) = left (cs[i.val]'(by rw [word_length]; exact i.isLt)) := by
    simpa [cs,word,add_assoc,add_comm (1:ℤ) (i.val:ℤ)] using L i.succ
  have rt (i : Fin n) : g (q+1+i.val) = right (cs[i.val]'(by rw [word_length]; exact i.isLt)) := by
    simpa [cs,word,add_assoc,add_comm (1:ℤ) (i.val:ℤ)] using R i.succ
  have pass (side : Bool) (v : Mode) (out : List Digit) :
      Runs prog f g ⟨if side then ⟨.back,v⟩ else forward true v,p,q,out⟩ (n+1)
        ⟨forward side (finish (advance_ v c) cs),p+(n+1:ℕ),q+(n+1:ℕ),
         out++written side v (word (n+1) x.val y.val true)⟩ := by
    have h := begin_word side v p q out f g a b lh rh
    have t := sweep side n (x.val/2) (y.val/2) f g (p+1) (q+1) (advance_ v c)
      (out++[outBit side v c]) lt rt
    simpa [cs,c,a,b,word,written,List.append_assoc,add_assoc,add_comm (1:ℕ) n,
      add_comm (1:ℤ) (n:ℤ)] using h.chain prog t
  let m₁ := finish (advance_ m c) cs
  let out := old++written false m (word (n+1) x.val y.val true)
  have h₁ := pass false m old
  have h₂ := turn m₁ (p+(n+1:ℕ)) (q+(n+1:ℕ)) out f g edge
  have h₃ := backward n (p+(n+1:ℕ)-1) (q+(n+1:ℕ)-1) f g m₁ out (by
    intro i hi
    let j : Fin n := ⟨n-1-i,by omega⟩
    have pos : q+(n+1:ℕ)-1-i = q+1+j.val := by dsimp [j]; omega
    rw [pos,rt j]
    exact ⟨(cs[j.val]'(by rw [word_length]; exact j.isLt)).b,by simp [right,cs,start_false]⟩)
  have ep : p+(n+1:ℕ)-1-n=p := by omega
  have eq_ : q+(n+1:ℕ)-1-n=q := by omega
  rw [ep,eq_] at h₃
  have h₄ := pass true m₁ out
  refine ⟨finish (advance_ m₁ c) cs,?_⟩
  have full := ((h₁.chain prog h₂).chain prog h₃).chain prog h₄
  rw [show n+1+1+n+(n+1)=3*(n+1) by omega] at full
  simpa only [out,encoded,Bool.false_eq_true,if_false,if_true] using full

end Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct

#print axioms Paper7.NormalBarrier.QuotientRecovery.WalshTape.Direct.pair_pass
