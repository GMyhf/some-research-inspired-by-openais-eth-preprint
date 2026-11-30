import Paper7.AlgebraPermissionJetSeedFile

/-! Enumerate all little-endian polynomial masks on the actual bit
tape by ripple increments. No candidate, divisor or binary expansion
is present in the initial data. -/
namespace Paper7.PermissionModulusDigits
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter FinitePrecision
  PermissionJetProductCell PermissionJetLinearCells

def dest (w i:ℕ):=w+w*i
def piece (w count i:ℕ):List Row:=if i=0 then copyRows w 0 (dest w 0)
  else addRows w (dest w (i-1)) 0 (dest w i) (dest w count+4) true
def fill (w count k:ℕ):List Row:=(List.range k).flatMap (piece w count)
def code_ (w count:ℕ):List Row:=zeroRows w 0++fill w count count

theorem sweep (w count k:ℕ) (m:ℤ→Bool) (at0:view m 0 w=BitStream.low w 0 []) (lim:k≤count):
    let out:=rows 0 m (fill w count k)
    (∀j:ℕ,j<w → out j=m j) ∧ ∀i,i<k → view out (dest w i) w=BitStream.low w i []:=by
  induction k with
  | zero=>simp [fill,rows]
  | succ k ih=>
    let old:=rows 0 m (fill w count k)
    have start:=ih (by omega)
    have natural:view old 0 w=BitStream.low w 0 []:=(below_view m old w 0 w start.1 (by omega)).trans at0
    have width:w≤dest w k:=Nat.le_add_right _ _
    have space:dest w k+w≤dest w count+4:=(after w w _ _ (show k<count by omega)).trans (Nat.le_add_right _ _)
    have block_: (∀j:ℕ,j<dest w k → rows 0 old (piece w count k) j=old j) ∧
        view (rows 0 old (piece w count k)) (dest w k) w=BitStream.low w k []:=by
      by_cases zero:k=0
      · subst k;rw [piece,if_pos rfl]
        exact ⟨fun j hj=>copy_other w 0 _ _ old (.inl hj),(copy_value w 0 _ old (.inl (by simp [dest]))).trans natural⟩
      · have pred:k-1<k:=by omega
        have first:dest w (k-1)+w≤dest w k:=after w w _ _ pred
        rw [piece,if_neg zero]
        refine ⟨add_old w _ 0 _ _ old true first (by omega) space,?_⟩
        have got:=add_value w _ 0 _ _ (k-1) 0 old true first (by omega) space (start.2 _ pred) natural
        simpa only [BitStream.digit,if_true,Nat.add_zero,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr zero)] using got
    dsimp only;simp only [fill,List.range_succ,List.flatMap_append,List.flatMap_singleton,rows_append]
    refine ⟨fun j hj=>(block_.1 j (hj.trans_le width)).trans (start.1 j hj),?_⟩
    intro i hi
    by_cases last:i=k
    · subst i;exact block_.2
    · have prev:i<k:=by omega
      exact (below_view old _ _ _ w block_.1 (after w w _ _ prev)).trans (start.2 i prev)

theorem digits (w count:ℕ) (m:ℤ→Bool) (i k:ℕ) (hi:i<count) (hk:k<w):
    rows 0 m (code_ w count) (dest w i+k:ℕ)=i.testBit k:=by
  rw [code_,rows_append]
  have val:=(sweep w count count (rows 0 m (zeroRows w 0)) (zero_value w 0 m) le_rfl).2 i hi
  exact (low_at ..).mp val ⟨k,hk⟩

def destT (w i:Term h):Term h:=w.plus (w.times i)
def stageT (w count i:Term h):Family h:=
  .branch i (.constant 0) (copyTemplate w (.constant 0) (destT w (.constant 0)))
    (addTemplate w (destT w (i.minus (.constant 1))) (.constant 0) (destT w i) ((destT w count).plus (.constant 4)) true)
def fullT (w count:Term h):Family h:=
  .seq (zeroTemplate w (.constant 0)) (.each count (stageT w.up count.up (.var (Fin.last h))))
theorem one (w count i:Term h) (v:Fin h→ℕ):(stageT w count i).rows v=piece (w.eval v) (count.eval v) (i.eval v):=by
  simp only [stageT,Family.rows,add_template,copy_template,destT,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,dest,piece]
theorem printed (w count:Term h) (v:Fin h→ℕ):(fullT w count).rows v=code_ (w.eval v) (count.eval v):=by
  simp only [fullT,Family.rows,zero_template,one,Term.lifted,Term.eval,extend,Fin.lastCases_last,code_,fill]
#print axioms digits
#print axioms printed
end Paper7.PermissionModulusDigits
