import Paper7.NativePhysicalMeasuredDimensions
import Paper7.NativePhysicalStreamSource

/-! Bind the five actual derived integers used by the source file.
Each candidate is tested against the computed dyadic grid and the
initial input contains only the original integer parameters. -/
namespace Paper7.NativePhysicalSlots.File
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public PermissionBareRecordRelation Stream

def chooseWidth (b u x:Term k) (P:Plan (k+1)):Plan k:=select_ (widthAt b.up u.up x.up index) P
def choosePower (b u x:Term k) (P:Plan (k+1)):Plan k:=select_ (powerAt b.up u.up x.up index) P
theorem choose_width (b u x:Term k) (P:Plan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (small:x.eval v<u.eval v):
    text_ (u.eval v) m C (chooseWidth b u x P) v=text_ (u.eval v) m C P (extend v (x.eval v).size):=by
  have le_:(x.eval v).size≤x.eval v:=Nat.size_le.mpr Nat.lt_two_pow_self
  apply selected_ _ _ _ _ _ _ _ (le_.trans_lt small)
  intro t ht
  have observed:=measured_width b.up u.up x.up index (extend v t) m C (by simpa only [Term.lifted] using grid)
    (by rw [index_value,Term.lifted];exact ht.le) (by simpa only [Term.lifted] using small.le)
  simpa only [Term.lifted,index_value] using observed
theorem choose_power (b u x:Term k) (P:Plan (k+1)) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (exp_:x.eval v≤u.eval v) (small:2^x.eval v<u.eval v):
    text_ (u.eval v) m C (choosePower b u x P) v=text_ (u.eval v) m C P (extend v (2^x.eval v)):=by
  apply selected_ _ _ _ _ _ _ _ small
  intro t ht
  have found:=read_power b.up u.up x.up index (extend v t) m C (by simpa only [Term.lifted] using grid)
    (by simpa only [Term.lifted] using exp_) (by rw [index_value,Term.lifted];exact ht.le)
  simpa only [Term.lifted,index_value] using found

def discover (b u B w K a d:Term k) (P:Plan (k+5)):Plan k:=
  chooseWidth b u B (chooseWidth b.up u.up w.up (chooseWidth b.up.up u.up.up K.up.up
    (choosePower b.up.up.up u.up.up.up a.up.up.up (choosePower b.up.up.up.up u.up.up.up.up d.up.up.up.up P))))
def found (v:Fin k→ℕ) (B w K a d:ℕ):Fin (k+5)→ℕ:=extend (extend (extend (extend (extend v B.size) w.size) K.size) (2^a)) (2^d)

theorem discovered (b u B w K a d:Term k) (P:Plan (k+5)) (v:Fin k→ℕ) (m:ℤ→Bool) (C:ℕ)
    (grid:Powers m (b.eval v) (u.eval v) C) (bs:B.eval v<u.eval v) (ws:w.eval v<u.eval v) (ks:K.eval v<u.eval v)
    (as_:2^a.eval v<u.eval v) (ds:2^d.eval v<u.eval v):
    text_ (u.eval v) m C (discover b u B w K a d P) v=text_ (u.eval v) m C P (found v (B.eval v) (w.eval v) (K.eval v) (a.eval v) (d.eval v)):=by
  have aSmall:a.eval v≤u.eval v:=(Nat.lt_two_pow_self).le.trans as_.le
  have dSmall:d.eval v≤u.eval v:=(Nat.lt_two_pow_self).le.trans ds.le
  unfold discover found
  rw [choose_width _ _ _ _ _ _ _ grid bs]
  have width_ {j:ℕ} (gridBase limit arg:Term j) (Q:Plan (j+1)) (z:Fin j→ℕ)
      (bb:gridBase.eval z=b.eval v) (ll:limit.eval z=u.eval v) (ok:arg.eval z<u.eval v):
      text_ (u.eval v) m C (chooseWidth gridBase limit arg Q) z=text_ (u.eval v) m C Q (extend z (arg.eval z).size):=by
    simpa only [ll] using choose_width gridBase limit arg Q z m C (by rwa [bb,ll]) (by rwa [ll])
  have power_ {j:ℕ} (gridBase limit arg:Term j) (Q:Plan (j+1)) (z:Fin j→ℕ)
      (bb:gridBase.eval z=b.eval v) (ll:limit.eval z=u.eval v) (lo:arg.eval z≤u.eval v) (ok:2^arg.eval z<u.eval v):
      text_ (u.eval v) m C (choosePower gridBase limit arg Q) z=text_ (u.eval v) m C Q (extend z (2^arg.eval z)):=by
    simpa only [ll] using choose_power gridBase limit arg Q z m C (by rwa [bb,ll]) (by rwa [ll]) (by rwa [ll])
  rw [width_ _ _ _ _ _ (by simp only [Term.lifted]) (by simp only [Term.lifted]) (by simpa only [Term.lifted] using ws)]
  rw [width_ _ _ _ _ _ (by simp only [Term.lifted]) (by simp only [Term.lifted]) (by simpa only [Term.lifted] using ks)]
  rw [power_ _ _ _ _ _ (by simp only [Term.lifted]) (by simp only [Term.lifted]) (by simpa only [Term.lifted] using aSmall) (by simpa only [Term.lifted] using as_)]
  rw [power_ _ _ _ _ _ (by simp only [Term.lifted]) (by simp only [Term.lifted]) (by simpa only [Term.lifted] using dSmall) (by simpa only [Term.lifted] using ds)]
  simp only [Term.lifted]
end Paper7.NativePhysicalSlots.File
#print axioms Paper7.NativePhysicalSlots.File.discovered
