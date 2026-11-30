import Paper7.QuadraticVerifierPhysicalOutputGuard
import Paper7.QuadraticVerifierPhysicalOutputWord
import Paper7.QuadraticVerifierPhysicalStreamCount

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter NativeBinary

def safe (n r : ℕ):=Stream.base n r+(n+1)+(n+1)+3
def fromT (N R : Term k):=(Stream.accT N R).plus R
def safeT (N R : Term k):=(((Stream.baseT N R).plus (successor N)).plus (successor N)).plus (.constant 3)
def finish (N R : Term k):Family k:=
  guard (records (successor N) (fromT N R) (safeT N R)) (.constant 0) (safeT N R)
theorem safe_eq (N R : Term k) (v : Fin k→ℕ):(safeT N R).eval v=safe (N.eval v) (R.eval v):=by
  simp only [safeT,safe,successor,Term.plus,Term.eval,Bin.eval,Stream.base_eq]
theorem source_eq (N R : Term k) (v : Fin k→ℕ):(fromT N R).eval v=Stream.acc (N.eval v) (R.eval v)+R.eval v:=by
  simp only [fromT,Term.plus,Term.eval,Bin.eval,Stream.acc_eq]

theorem untouched (N R : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (off:m 0=false):
    agree (Stream.base (N.eval v) (R.eval v)) (rows 0 m ((finish N R).rows v)) m:=by
  intro i small;rw [finish,guarded]
  · simp [off,Term.eval]
  · rw [safe_eq];unfold safe;omega

theorem kept (qs : List (Poly n)) (j : ℕ) (old new_ : ℤ→Bool) (seen:Stream.State old qs j) (same:agree (Stream.base n qs.length) new_ old):
    Stream.State new_ qs j:=by
  refine ⟨?_,?_,?_⟩
  · intro i x hx;have h:=seen.original i x hx;exact ⟨h.1,(same _ h.1).trans h.2⟩
  · intro i;have h:=seen.key i;exact ⟨h.1,(same _ h.1).trans h.2⟩
  · exact (view_congr new_ old _ _ (by intro i h;apply same;change Stream.acc n qs.length+i<Stream.acc n qs.length+Stream.width n qs.length;omega)).trans seen.total

theorem sent (N R : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (on:m 0=true):
    let n:=N.eval v;let r:=R.eval v;let w:=n+1;let b:=rows 0 m ((finish N R).rows v)
    b 0=true ∧ NativeBinary.view b 1 (w+1+w)=word (NativeBinary.view m (Stream.acc n r+r) w):=by
  let n:=N.eval v;let r:=R.eval v;let w:=n+1;let src:=Stream.acc n r+r;let a:=safe n r
  let code:=records (successor N) (fromT N R) (safeT N R);let B:=rows 0 m (outputRows w src a)
  let end_:=rows 0 m ((finish N R).rows v)
  have reserve:src+w≤a:=by
    change Stream.acc n r+r+(n+1)≤Stream.acc n r+(n+r+1)+(n+1)+(n+1)+3;omega
  have low:2+w+w≤a:=by dsimp [a,safe,w];omega
  have form:=packed w src a m reserve low
  have equality (i : ℕ) (hi:i≤a):end_ i=B i:=by
    change rows 0 m ((guard code (.constant 0) (safeT N R)).rows v) i=_
    rw [guarded _ _ _ _ _ _ (by rw [safe_eq];exact hi)]
    change (if m 0 then rows 0 m (code.rows v) i else m i)=_
    rw [if_pos on];unfold code;rw [printed,safe_eq,source_eq];rfl
  have data:=view_congr end_ B 1 (w+1+w) (by intro i h;exact equality _ (by omega))
  exact ⟨(equality 0 (Nat.zero_le _)).trans (form.1.trans on),data.trans form.2⟩

def pass (N R : Term k):Family k:=.seq (Stream.round N R) (finish N R)

theorem nextPass (N R : Term k) (v : Fin k→ℕ) (qs : List (Poly n)) (m : ℤ→Bool) (j : ℕ)
    (dim:N.eval v=n) (rank:R.eval v=qs.length) (more:j+1<2^qs.length) (start:Stream.State m qs j):
    let F:=rows 0 m ((pass N R).rows v)
    Stream.State F qs (j+1) ∧ F 0=false:=by
  let Q:=rows 0 m ((Stream.round N R).rows v)
  have turn:=Stream.transition N R v m qs j dim rank (by omega) start
  have off:Q 0=false:=turn.2.trans (decide_eq_false (by omega))
  have saved:=untouched N R v Q off;rw [dim,rank] at saved
  have home:=saved 0 (by unfold Stream.base Stream.width;omega)
  simpa only [pass,Family.rows,Flat.rows_append] using And.intro (kept qs _ Q _ turn.1 saved) (home.trans off)

theorem lastPass (N R : Term k) (v : Fin k→ℕ) (qs : List (Poly n)) (m : ℤ→Bool) (j : ℕ)
    (dim:N.eval v=n) (rank:R.eval v=qs.length) (last:j+1=2^qs.length) (start:Stream.State m qs j):
    let F:=rows 0 m ((pass N R).rows v);let w:=n+1
    F 0=true ∧ NativeBinary.view F 1 (w+1+w)=word (BitStream.low w (zeros qs.get).card []):=by
  let Q:=rows 0 m ((Stream.round N R).rows v)
  have turn:=Stream.transition N R v m qs j dim rank (by omega) start
  have on:Q 0=true:=turn.2.trans (decide_eq_true last)
  have answer:=Stream.answer_bits qs Q (last ▸ turn.1)
  have end_:=sent N R v Q on;dsimp only at end_;rw [dim,rank,answer] at end_
  simpa only [pass,Family.rows,Flat.rows_append] using end_

end Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Walsh.Exported.lastPass

