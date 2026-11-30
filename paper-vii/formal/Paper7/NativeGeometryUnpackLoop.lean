import Paper7.NativeGeometryUnpack
import Paper7.NativeFixedBlocks

/-! Unpack every actual column coordinate into two real contiguous
arrays. The same original source prefix survives the entire loop. -/
namespace Paper7.NativeGeometryUnpack
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter

def loopRows (lo hi source indexAt tileAt count:ℕ):List Row:=
  (List.range count).flatMap (fun j=>code lo hi (source+(lo+hi)*j)
    (indexAt+(lo+hi)*j) (tileAt+lo*j))

theorem prefix_value (lo hi source indexAt tileAt N:ℕ) (r q:ℕ→ℕ) (m:ℤ→Bool)
    (residue:∀j,j<N → r j<2^lo) (quotient:∀j,j<N → q j<2^hi)
    (inputfit:source+(lo+hi)*N ≤ indexAt) (banks:indexAt+(lo+hi)*N≤tileAt)
    (raw:∀j,j<N → view m (source+(lo+hi)*j) (lo+hi)=
      (BitStream.low (lo+hi) (r j+2^lo*q j) []).reverse) (count:ℕ) (within:count≤N):
    let out:=rows 0 m (loopRows lo hi source indexAt tileAt count)
    (∀z:ℕ,(z < indexAt ∨ indexAt+(lo+hi)*count≤z) →
      (z < tileAt ∨ tileAt+lo*count≤z) → out z=m z) ∧
    (∀j,j<count → view out (indexAt+(lo+hi)*j) (lo+hi)=(BitStream.low (lo+hi) (q j) []).reverse) ∧
    (∀j,j<count → view out (tileAt+lo*j) lo=(BitStream.low lo (r j) []).reverse):=by
  induction count with
  | zero=>
    simp only [loopRows,List.range_zero,List.flatMap_nil,rows,Nat.not_lt_zero,IsEmpty.forall_iff,
      implies_true,and_true]
  | succ i ih=>
    have first:=ih (by omega)
    let mid:=rows 0 m (loopRows lo hi source indexAt tileAt i)
    have before (z:ℕ) (hz:z < indexAt):mid z=m z:=first.1 z (Or.inl hz) (Or.inl (by omega))
    have widthEnd:(lo+hi)*i+(lo+hi)≤(lo+hi)*N:=by
      have h:=Nat.mul_le_mul_left (lo+hi) (show i+1≤N by omega)
      simpa only [Nat.mul_add,Nat.mul_one] using h
    have raw_:view mid (source+(lo+hi)*i) (lo+hi)=
        (BitStream.low (lo+hi) (r i+2^lo*q i) []).reverse:=by
      apply Eq.trans ?_ (raw i (by omega))
      apply view_congr;intro b hb;exact before _ (by omega)
    have next_:=value lo hi (source+(lo+hi)*i) (indexAt+(lo+hi)*i) (tileAt+lo*i)
      (r i) (q i) mid (residue i (by omega)) (quotient i (by omega)) (by omega) (by omega) raw_
    have split:loopRows lo hi source indexAt tileAt (i+1)=loopRows lo hi source indexAt tileAt i++
        code lo hi (source+(lo+hi)*i) (indexAt+(lo+hi)*i) (tileAt+lo*i):=by
      simp only [loopRows,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    dsimp only
    rw [split,rows_append]
    refine ⟨?_,?_,?_⟩
    · intro z indexAway tileAway
      have wi:(lo+hi)*(i+1)=(lo+hi)*i+(lo+hi):=by rw [Nat.mul_add,Nat.mul_one]
      have li:lo*(i+1)=lo*i+lo:=by rw [Nat.mul_add,Nat.mul_one]
      exact (next_.1 z (by omega) (by omega)).trans (first.1 z (by omega) (by omega))
    · intro j hj
      by_cases old:j < i
      · have widthBefore:(lo+hi)*j+(lo+hi)≤(lo+hi)*i:=by
          have h:=Nat.mul_le_mul_left (lo+hi) (show j+1 ≤ i by omega)
          simpa only [Nat.mul_add,Nat.mul_one] using h
        apply Eq.trans ?_ (first.2.1 j old)
        apply view_congr
        intro b hb
        exact next_.1 (indexAt+(lo+hi)*j+b) (Or.inl (by omega)) (Or.inl (by omega))
      · have eq:j=i:=by omega
        subst j
        exact next_.2.1
    · intro j hj
      by_cases old:j < i
      · have tileBefore:lo*j+lo≤lo*i:=by
          have h:=Nat.mul_le_mul_left lo (show j+1 ≤ i by omega)
          simpa only [Nat.mul_add,Nat.mul_one] using h
        apply Eq.trans ?_ (first.2.2 j old)
        apply view_congr
        intro b hb
        exact next_.1 (tileAt+lo*j+b) (Or.inr (by omega)) (Or.inl (by omega))
      · have eq:j=i:=by omega
        subst j
        exact next_.2.2

theorem loop_value (lo hi source indexAt tileAt N:ℕ) (r q:ℕ→ℕ) (m:ℤ→Bool)
    (residue:∀j,j<N → r j<2^lo) (quotient:∀j,j<N → q j<2^hi)
    (inputfit:source+(lo+hi)*N ≤ indexAt) (banks:indexAt+(lo+hi)*N≤tileAt)
    (raw:∀j,j<N → view m (source+(lo+hi)*j) (lo+hi)=
      (BitStream.low (lo+hi) (r j+2^lo*q j) []).reverse):
    let out:=rows 0 m (loopRows lo hi source indexAt tileAt N)
    (∀z:ℕ,z < indexAt → out z=m z) ∧
    view out indexAt (N*(lo+hi))=NativeMoment.indexFile (lo+hi) N q ∧
    view out tileAt (N*lo)=NativeMoment.indexFile lo N r:=by
  have result_:=prefix_value lo hi source indexAt tileAt N r q m residue quotient inputfit banks raw N le_rfl
  dsimp only
  refine ⟨fun z hz=>result_.1 z (Or.inl hz) (Or.inl (by omega)),?_,?_⟩
  · exact NativeFixedBlocks.collected _ _ _ _ _ result_.2.1
  · exact NativeFixedBlocks.collected _ _ _ _ _ result_.2.2

def loopT (lo hi source indexAt tileAt N:Term k):Family k:=
  .each N (codeT lo.up hi.up (source.up.plus ((lo.up.plus hi.up).times (.var (Fin.last k))))
    (indexAt.up.plus ((lo.up.plus hi.up).times (.var (Fin.last k))))
    (tileAt.up.plus (lo.up.times (.var (Fin.last k)))))

theorem loop_printed (lo hi source indexAt tileAt N:Term k) (v:Fin k→ℕ):
    (loopT lo hi source indexAt tileAt N).rows v=
      loopRows (lo.eval v) (hi.eval v) (source.eval v) (indexAt.eval v) (tileAt.eval v) (N.eval v):=by
  simp only [loopT,Family.rows,printed,Term.plus,Term.times_value,Term.eval,Bin.eval,
    Term.lifted,extend,Fin.lastCases_last,loopRows]

#print axioms loop_value
#print axioms loop_printed
end Paper7.NativeGeometryUnpack
