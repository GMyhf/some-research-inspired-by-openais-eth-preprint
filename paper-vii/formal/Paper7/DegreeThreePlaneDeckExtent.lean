import Paper7.DegreeThreePlaneDeckNames

/-! A split on a crossing slot keeps its physical entry or exit as
specified by the direction of the old wire. Selected and unselected
old slot addresses are tracked precisely through the complete phase. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
def Fresh {A:Type} (f:ℕ→A) (k:ℕ):Prop:=∀i < k, ∀j < i, f j≠f i
theorem Fresh.small {A:Type} {f:ℕ→A} {k k':ℕ} (h:Fresh f k) (le_:k'≤k):Fresh f k':=
  fun i hi j hj=>h i (hi.trans_le le_) j hj
theorem fresh_fins {A:Type} (f:ℕ→A) {k:ℕ} (h:Function.Injective (fun j:Fin k=>f j.val)):Fresh f k:=by
  intro i cap j small eq
  have same:=@h ⟨j,small.trans cap⟩ ⟨i,cap⟩ eq
  exact (Nat.ne_of_lt small) (congrArg Fin.val same)

def offset (b:Bool):ℕ:=if b then 3 else 0
def splitAddress (m hit:ℕ) (side:Bool) (e:ℕ):ℕ:=if e=hit then m+offset side else e
def after (C:Code L) (tr:ℕ→L) (side:ℕ→Bool) (e:ℕ):ℕ→ℕ
  | 0=>e
  | k+1=>splitAddress (deckCode C tr k).m ((deckCode C tr k).mark (Series.keep k (tr k))) (side k) (after C tr side e k)

theorem split_tail (R:View W C) (l:L) (b:Bool) (e:W.E):
    (diamondView R l).e (Tails.splitEmb (W.signal l) (fun _=>b) e)=splitAddress C.m (C.mark l) b (R.e e):=by
  change appended C.m (fun d:Diamond.Kept (W.signal l)=>R.e d.val) (Tails.split (W.signal l) (fun _:W.E=>b) e)=_
  rw [R.mark];unfold Tails.split splitAddress
  by_cases h:e=W.signal l
  · rw [dif_pos h,if_pos (congrArg R.e h)];cases b <;>rfl
  · rw [dif_neg h,if_neg (fun z=>h (R.e_inj z))];rfl

theorem deck_extent (R:View W C) (tr:ℕ→L) (side:ℕ→Bool) (k:ℕ)
    (h:∀i<k,∀t:W.G.Tour,t.Uses (W.signal (tr i))) (e:W.E):
    (deckView R tr k).e ((DeckTails.build W tr side k h).extent e)=after C tr side (R.e e) k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    let old:=DeckTails.build W tr side k (fun i hi=>h i (by omega))
    have next:=split_tail (deckView R tr k) (Series.keep k (tr k)) (side k) (old.extent e)
    have val:(deckView R tr k).e (old.extent e)=after C tr side (R.e e) k:=ih _
    exact next.trans (by rw [val];rfl)

theorem unchanged (R:View W C) (tr:ℕ→L) (side:ℕ→Bool) (e k:ℕ) (fresh:Fresh tr k)
    (absent:∀i<k,e≠C.mark (tr i)):after C tr side e k=e:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    have last:=deck_keep R tr (tr k) k (fresh k (by omega))
    rw [after,last,ih (fresh.small (by omega)) (fun i hi=>absent i (by omega)),splitAddress,if_neg (absent k (by omega))]

theorem crossed_tail (R:View W C) (tr:ℕ→L) (side:ℕ→Bool) (k j:ℕ) (earlier:j<k) (fresh:Fresh tr k):
    after C tr side (C.mark (tr j)) k=C.m+4*j+offset (side j):=by
  induction k with
  | zero=>omega
  | succ k ih=>
    have free:=fresh k (by omega)
    rw [after,deck_keep R tr _ k free,deck_slots,splitAddress]
    by_cases same:j=k
    · subst j
      have untouched:∀i<k,C.mark (tr k)≠C.mark (tr i):=fun i hi eq=>free i hi (mark_inj R eq).symm
      rw [unchanged R tr side _ k (fresh.small (by omega)) untouched,if_pos rfl]
    · rw [ih (by omega) (fresh.small (by omega)),if_neg (by have z:=mark_lt R (tr k);omega)]
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.crossed_tail
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.deck_extent
