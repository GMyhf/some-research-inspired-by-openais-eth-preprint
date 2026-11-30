import Paper7.QuadraticVerifierPhysicalStreamLayout
import Paper7.QuadraticVerifierPhysicalMaskIncrement

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Cuboid Interpreter
open FinitePrecision

def charge (N R : Term k):Family k:=accumulator (countWidth N R) N (accT N R) (slotT (currentT N R) N N)
  (roomT (currentT N R) N N) (scratchT N R)
def work (N R : Term k):Family k:=.seq (prepare N R) (charge N R)
def round (N R : Term k):Family k:=.seq (work N R) (advanceMask R (masksT N R) (scratchT N R))

theorem charged (N R : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly n)) (j : ℕ)
    (nv:N.eval v=n) (rv:R.eval v=qs.length) (start:State old qs j):
    let m:=rows 0 old ((work N R).rows v);let r:=qs.length
    NativeBinary.view m (acc n r) (width n r)=NativeBinary.encode (width n r) ((partialSum qs.get (j+1):ℤ):Word (width n r)) ∧ agree (acc n r) m old:=by
  let r:=qs.length;let q:=weighted qs.get (character r j)
  let z:=conclude n q (some 0);let m:=rows 0 old ((prepare N R).rows v);let m2:=rows 0 m ((charge N R).rows v)
  have data:=prepared N R v old qs j nv rv start
  have W:(countWidth N R).eval v=width n r:=by rw [width_eq,nv,rv]
  have A:(accT N R).eval v=acc n r:=by rw [acc_eq,nv,rv]
  have B:(scratchT N R).eval v=scratch n r:=by rw [scratch_eq,nv,rv]
  have P:(slotT (currentT N R) N N).eval v=slot (current n r) n n:=by rw [slot_eq,current_eq,nv,rv]
  have M:(roomT (currentT N R) N N).eval v=room (current n r) n n:=by rw [room_eq,current_eq,nv,rv]
  have lo:acc n r+width n r≤base n r:=le_rfl
  have prev:NativeBinary.view m (acc n r) (width n r)=NativeBinary.encode (width n r) ((partialSum qs.get j:ℤ):Word (width n r)):=
    (NativeBinary.below_view old m (base n r) (acc n r) (width n r) data.2 lo).trans start.total
  have lim:limited z.2 n:=by simpa only [Nat.zero_add] using conclude_limit n q (some 0) 0 (by simp [limited])
  have op:=addition (countWidth N R) N (accT N R) (slotT (currentT N R) N N) (roomT (currentT N R) N N) (scratchT N R)
    v m z.1 z.2 (partialSum qs.get j) (by rw [A,W,B];exact lo.trans (before n r)) (by rw [P,B];exact sign_space n r)
    (by rw [P];exact data.1.sign) (by rw [M,B,nv];exact data.1.bits) (nv ▸ lim) (by rw [W,A];exact prev)
  have tally:QuadraticVerifier.phase z.1*amount z.2=item qs.get j:=by simpa only [amount,pow_zero,one_mul] using conclude_value n q (some 0)
  have amount_:partialSum qs.get j+QuadraticVerifier.phase z.1*amount z.2=partialSum qs.get (j+1):=by rw [tally,sum_next]
  have total:=op.1;rw [A,W,amount_] at total
  have untouched:agree (acc n r) m2 old:=by
    intro i small
    have in_:i<base n r:=small.trans_le (Nat.le_add_right ..)
    exact (op.2 i (by rw [B];exact in_.trans_le (before n r)) (Or.inl (small.trans_eq A.symm))).trans (data.2 i in_)
  simpa only [work,Family.rows,Flat.rows_append] using And.intro total untouched

theorem transition (N R : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly n)) (j : ℕ)
    (nv:N.eval v=n) (rv:R.eval v=qs.length) (small:j<2^qs.length) (start:State old qs j):
    let m:=rows 0 old ((round N R).rows v)
    State m qs (j+1) ∧ m 0=decide (j+1=2^qs.length):=by
  let r:=qs.length;let B:=base n r;let H:=scratch n r;let ms:=masks n r;let a:=acc n r;let w:=width n r
  let mid:=rows 0 old ((work N R).rows v);let end_:=rows 0 mid ((advanceMask R (masksT N R) (scratchT N R)).rows v)
  have M:(masksT N R).eval v=ms:=by rw [masks_eq,nv,rv]
  have S:(scratchT N R).eval v=H:=by rw [scratch_eq,nv,rv]
  have lo:ms+r=a:=rfl;have full:a+w=B:=rfl;have high:B≤H:=before n r
  have non:0<ms:=by dsimp [ms,masks];omega
  have paid:=charged N R v old qs j nv rv start
  have keys:Mask mid H ms (character r j):=by
    intro i;have hi:=i.isLt;have adr:ms+i.val<a:=by omega
    exact ⟨by omega,(paid.2 _ adr).trans (start.key i).2⟩
  have step_:=incremented R (masksT N R) (scratchT N R) v mid r j rv small (M ▸ non) (by rw [M,S];omega) (by rw [M,S];exact keys)
  have other (i : ℕ) (low:i<B) (not0:i≠0) (range_:i<ms ∨ a ≤ i):end_ i=mid i:=
    step_.2.2 i (by rw [S];omega) not0 (by rwa [M,lo])
  have data:State end_ qs (j+1):=by
    refine ⟨?_,?_,?_⟩
    · intro idx t ht;have bound:=Nat.mul_le_mul_right (polyCells n) (Nat.succ_le_of_lt idx.isLt)
      rw [Nat.succ_mul] at bound
      let off:=1+idx.val*polyCells n+t
      have inside:off<ms:=by dsimp only [off,ms,masks,r];omega
      have entry:=start.original idx t ht
      have fee:off<acc n qs.length:=by change off<a;omega
      exact ⟨entry.1,((other off (by omega) (by dsimp [off];omega) (Or.inl inside)).trans (paid.2 off fee)).trans entry.2⟩
    · intro i;have fit:=i.isLt;have h:=step_.2.1 i;rw [M] at h
      exact ⟨by change ms+i.val<B;omega,h.2⟩
    · have same:=NativeBinary.view_congr end_ mid a w (by intro i within;exact other _ (by omega) (by omega) (Or.inr (Nat.le_add_right ..)))
      exact same.trans paid.1
  simpa only [round,Family.rows,Flat.rows_append] using And.intro data step_.1

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Stream.transition

