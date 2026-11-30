import Paper7.DNNFExplicitNativeFileRun
import Paper7.AlgebraPermissionExposedPackingFormula

/-! The sparse final occupancy relation is evaluated on the physical
last-timestep threshold bit. Full cell coordinates use two base-64
low digits, so reading all words needs no division operation. -/
namespace Paper7.PermissionBareSegmentBits
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree
open PermissionExposedFirstFit PermissionExposedPackingBits PermissionExposedGrid4
open PermissionExposedPackingFormula DNNF.Explicit.NativeLayout
open CircuitLanguages.Preparation

def coord (Q H row col z:ℕ):=(col*(4096*Q)+row)*H+z
def key (Q H row col z:Term d):Term d:=
  ((col.times ((Term.constant 4096).times Q)).plus row).times H |>.plus z

theorem key_value (Q H row col z:Term d) (v:Fin d→ℕ):
    (key Q H row col z).eval v=coord (Q.eval v) (H.eval v) (row.eval v) (col.eval v) (z.eval v):=by
  simp only [key,coord,Term.plus,Term.times_value,Term.eval,Bin.eval]

def lastBit (A K Q R row col z:Term d):Formula d:=
  .branch K (.constant 0) (.fixed false) (.bit (A.plus (addr (((Term.constant 2).times K).times Q)
    (Q.plus (.constant 2)) Q R (K.minus (.constant 1)) (row.plus (.constant 2)) col z)))

theorem last_read (A K Q R row col z:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (q:ℕ) [NeZero q]
    (es:ℕ→Pair q) (r c:Fin q) (qq:Q.eval v=q) (rr:row.eval v=r.val) (cc:col.eval v=c.val)
    (ht:z.eval v<R.eval v) (data_:returned (R.eval v) (K.eval v) (A.eval v) es m):
    Means (lastBit A K Q R row col z) v m (A.eval v+PermissionExposedMeasuredLayout.cells (K.eval v) q (R.eval v))
      (z.eval v<state (R.eval v) es (K.eval v) r c):=by
  by_cases h:K.eval v=0
  · apply if_true _ _ _ _ h;apply equal (no ..);simp [h,state]
  · have k:K.eval v-1<K.eval v:=by omega
    have succ:K.eval v-1+1=K.eval v:=by omega
    apply if_false _ _ _ _ h
    let j:=K.eval v-1;let R₀:=R.eval v;let k₀:=K.eval v;let a:=A.eval v
    have addr_:(A.plus (addr (((Term.constant 2).times K).times Q) (Q.plus (.constant 2)) Q R
        (K.minus (.constant 1)) (row.plus (.constant 2)) col z)).eval v=
      a+place (2*k₀*q) q R₀ j (r.val+2) c.val (z.eval v):=by
      simp only [Term.plus,Term.minus,Term.eval,Bin.eval,evaluate,Term.times_value,qq,rr,cc]
      rfl
    apply read_
    · rw [addr_];apply Nat.add_lt_add_left
      exact PermissionExposedMeasuredLayout.slot_inside _ _ _ _ _ _ _ k (Nat.add_lt_add_right r.isLt 2) c.isLt ht
    · rw [addr_,data_.1 j k _ (Nat.add_lt_add_right r.isLt 2) c _ ht]
      simp [values,c.isLt,r.isLt,j,succ]

def up3 (a:Term d):=a.up.up.up
def triple (v:Fin d→ℕ) (r c z:ℕ):=extend (extend (extend v r) c) z
theorem raised (a:Term d) (v:Fin d→ℕ) (r c z:ℕ):(up3 a).eval (triple v r c z)=a.eval v:=by
  simp only [up3,triple,Term.lifted]

def row_ (d:ℕ):Term (d+3):=(ResidueSlices.index d).up.up
def col_ (d:ℕ):Term (d+3):=(ResidueSlices.index (d+1)).up
def z_ (d:ℕ):Term (d+3):=ResidueSlices.index (d+2)
theorem names (v:Fin d→ℕ) (r c z:ℕ):(row_ d).eval (triple v r c z)=r ∧
    (col_ d).eval (triple v r c z)=c ∧ (z_ d).eval (triple v r c z)=z:=by
  simp only [row_,col_,z_,triple,ResidueSlices.index,Term.eval,Term.lifted,extend,Fin.lastCases_last,and_self]

def any3 (q cap:Term d) (f:Formula (d+3)):Formula d:=.any q (.any q.up (.any cap.up.up f))
theorem cube (q cap:Term d) (f:Formula (d+3)) (v:Fin d→ℕ) (m:ℤ→Bool) (t:ℕ) (P:ℕ→ℕ→ℕ→Prop)
    (ok:∀r<q.eval v,∀c<q.eval v,∀z<cap.eval v,Means f (triple v r c z) m t (P r c z)):
    Means (any3 q cap f) v m t (∃r<q.eval v,∃c<q.eval v,∃z<cap.eval v,P r c z):=by
  apply any_ _ _ _ _ _ (fun r=>∃c<q.eval v,∃z<cap.eval v,P r c z)
  intro r hr;rw [←Term.lifted q v r]
  apply any_ _ _ _ _ _ (fun c=>∃z<cap.eval v,P r c z)
  intro c hc;rw [←Term.lifted cap v r,←Term.lifted cap.up (extend v r) c]
  apply any_ _ _ _ _ _ (P r c)
  intro z hz;exact ok r hr c (by simpa only [Term.lifted] using hc) z (by simpa only [Term.lifted] using hz)

end Paper7.PermissionBareSegmentBits
#print axioms Paper7.PermissionBareSegmentBits.last_read
