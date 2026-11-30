import Paper7.CircuitOracleCompactRoutedBit
import Paper7.CircuitOracleCompactRewriteCells

namespace Paper7.CircuitLanguages.Relativized.CompactMemory
open Gates Counter.MarkScan CompactWords

def lowTag : Mark→Bool | .live | .dummy=>true | _=>false
def highTag : Mark→Bool | .rest | .dummy=>true | _=>false

theorem front (e : Entry) (ts : List Entry):
    lane (memory (e::ts)) 0 0=lowTag e.1 ∧ lane (memory (e::ts)) 0 1=highTag e.1:=by
  cases e with | mk s t=>cases s <;>exact ⟨rfl,rfl⟩
theorem tags (xs : List Entry) (p : ℕ) (hp:p<xs.length):
    lane (memory xs) p 0=lowTag xs[p].1 ∧ lane (memory xs) p 1=highTag xs[p].1:=by
  let pre:=xs.take p
  let rest:=xs.drop (p+1)
  let e:=xs[p]
  have sz:pre.length=p:=by simp [pre,Nat.min_eq_left hp.le]
  have e2:pre++e::rest=xs:=by dsimp [pre,rest,e];rw [List.getElem_cons_drop,List.take_append_drop]
  have per (h : ℕ):lane (memory xs) p h=lane (memory (e::rest)) 0 h:=by
    have eq:=shifted pre (e::rest) 0 h;simpa only [sz,Nat.add_zero,e2] using eq
  exact ⟨(per 0).trans (front e rest).1,(per 1).trans (front e rest).2⟩

theorem Ready.lane {raw m : ℤ→Bool} {n B : ℕ} (H:Ready raw m n B) (i j : ℕ) (bound:i*3+j<flagBase n):CompactWords.lane m i j=CompactWords.lane raw i j:=H.prefix_ _ bound

theorem word (c : Circuit w) (p : Fin (entries c).length) (ptr_:liveEntry (entries c)[p.val]=true):
    let B:=CircuitEncoding.Code.width w c.gates
    Preparation.Bounded.value (slice (entries c) p.val B) 0=CompactWords.num (memory (entries c)) p.val B:=by
  let B:=CircuitEncoding.Code.width w c.gates
  let val_:=CompactWords.num (memory (entries c)) p.val B
  have bounded:val_<2^B:=FiniteThreshold.number_lt _
  have digits_:digits (memory (entries c)) p.val B=FiniteThreshold.digits B val_:=
    FiniteThreshold.number_injective _ (FiniteThreshold.number_digits _ _ bounded).symm
  have eq:slice (entries c) p.val B=CircuitEncoding.Code.field B val_:=(window_field c p ptr_).symm.trans (congrArg List.ofFn digits_)
  change Preparation.Bounded.value (slice (entries c) p.val B) 0=val_
  rw [eq,Counter.CircuitScan.field_number _ _ bounded]

theorem new_fits (D : List (Fin w)) (g a : ℕ) (original:a<w+g):
    CompactFile.rename D a<2^(CircuitEncoding.Code.width D.length g):=by
  have room:=CircuitEncoding.Code.room D.length g
  rw [CompactFile.rename]
  split
  next h=>have fit:=List.idxOf_le_length (a:=⟨a,h⟩) (l:=D);omega
  next h=>omega

end Paper7.CircuitLanguages.Relativized.CompactMemory
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.tags
#print axioms Paper7.CircuitLanguages.Relativized.CompactMemory.word


