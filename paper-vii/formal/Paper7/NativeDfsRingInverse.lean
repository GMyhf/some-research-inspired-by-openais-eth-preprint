import Paper7.NativeJetOddInverse
import Paper7.AlgebraPermissionJetInverseRows

/-! General unit inversion inside a live ring-register bank. The
ordinary finite program computes its own residue-field seed. -/
namespace Paper7.NativeDfsRing
open NativeBinary FinitePrecision WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open PermissionJetProductCell PermissionJetRingRegisters PermissionJetInverseLoop PermissionJetInversePrint Polynomial
open scoped Polynomial

def inverseWord {R:Type} [CommRing R] (e w ell:ℕ) (x:R):R:=
  PermissionCoordinateUnit.lift x (w+ell) (PermissionCoordinateUnit.seed x (e-1))
def invRows (w ell e x t dest cap:ℕ):List Row:=
  let u:=cap+1+w
  let z:=pos false w ell e u (e-1)
  let fin:=pos true w ell e z (w+ell)
  PermissionJetSeedFile.full w (ell*e) (cap+1) u++
    (file false w ell e x t u (e-1)++(file true w ell e x t z (w+ell)++copyRows (NativeJetStore.size w ell e) fin dest))
def invT (w ell e x t dest cap:Term k):Family k:=
  let u:=(cap.plus (.constant 1)).plus w
  let n:=e.minus (.constant 1)
  let z:=posT false w ell e u n
  let fin:=posT true w ell e z (w.plus ell)
  .seq (PermissionJetSeedFile.fullT w (ell.times e) (cap.plus (.constant 1)) u)
    (.seq (fileT false w ell e x t u n) (.seq (fileT true w ell e x t z (w.plus ell))
      (copyTemplate (NativeJetStore.sizeT w ell e) fin dest)))

theorem inverse_rows (w ell e x t dest cap:Term k) (v:Fin k→ℕ):
    (invT w ell e x t dest cap).rows v=invRows (w.eval v) (ell.eval v) (e.eval v) (x.eval v) (t.eval v) (dest.eval v) (cap.eval v):=by
  simp only [invT,invRows,Family.rows,PermissionJetSeedFile.printed,file_rows,copy_template,posT,sizeT,NativeJetStore.sizeT,
    NativeJetStore.size,pos,PermissionJetSeedRound.size,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval]

theorem inverted (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a t d cap:ℕ) (x:AlgebraWord f w ell)
    (af:a+NativeJetStore.size w ell (n+1)≤cap+1) (tf:t+w*((n+1)*(n+1)*(n+1))≤cap+1) (df:d+NativeJetStore.size w ell (n+1)≤cap+1)
    (ax:rep f hm degree m a x) (tc:tableHolds m (n+1) t (table (n:=n) f w)):
    let out:=rows 0 m (invRows w ell (n+1) a t d cap)
    (∀j:ℕ,j≤cap→(j<d ∨ d+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out d (inverseWord (n+1) w ell x):=by
  let e:=n+1;let u:=cap+1+w;let z:=pos false w ell e u n;let fin:=pos true w ell e z (w+ell)
  let first:=PermissionJetSeedFile.full w (ell*e) (cap+1) u;let m0:=rows 0 m first
  let one:=file false w ell e a t u n;let m1:=rows 0 m0 one
  let two:=file true w ell e a t z (w+ell);let m2:=rows 0 m1 two
  have lower:cap+1≤u:=Nat.le_add_right ..;have next_:u≤z:=Nat.le_add_right ..;have final_:z≤fin:=Nat.le_add_right ..
  have init:=PermissionJetRingOne.initialized f hm degree w ell (cap+1) u m le_rfl
  have a0:=PermissionJetRingRegisters.unchanged f hm degree x init.1 af ax
  have t0:=table_keep _ m m0 init.1 tf tc
  have s0:=run_ f hm degree false m0 a t u n x 1 (af.trans lower) (tf.trans lower) a0 init.2 t0
  have a1:=PermissionJetRingRegisters.unchanged f hm degree x s0.1 (af.trans lower) a0
  have t1:=table_keep _ m0 m1 s0.1 (tf.trans lower) t0
  have s1:=run_ f hm degree true m1 a t z (w+ell) x (orbit false x 1 n) (af.trans (lower.trans next_)) (tf.trans (lower.trans next_)) a1 s0.2 t1
  have sx:rep f hm degree m2 fin (inverseWord e w ell x):=by
    rw [inverseWord,show e-1=n from rfl,←PermissionJetInverseLoop.seed,←lifted];exact s1.2
  have out:=NativeJetStore.copied f hm degree m2 fin d _ (Or.inr (df.trans (lower.trans (next_.trans final_)))) sx
  have code:invRows w ell e a t d cap=first++(one++(two++copyRows (NativeJetStore.size w ell e) fin d)):=rfl
  dsimp only;rw [show invRows w ell (n+1) a t d cap=_ from code]
  simp only [rows_append]
  refine ⟨?_,out⟩;intro j hj away
  exact (copy_other _ _ _ j m2 away).trans ((s1.1 j ((Nat.lt_succ.mpr hj).trans_le (lower.trans next_))).trans
    ((s0.1 j ((Nat.lt_succ.mpr hj).trans_le lower)).trans (init.1 j (Nat.lt_succ.mpr hj))))

theorem actual_inverse (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    [Fact (Irreducible (f.map PermissionCoordinateUnramified.red))] {w ell:ℕ} (hw:0<w) (hl:0<ell)
    (x:AlgebraWord f w ell) (unit:IsUnit x):inverseWord (n+1) w ell x=Ring.inverse x:=by
  have law:=PermissionCoordinateUnramified.actual f hm n w ell degree hw hl x unit
  have eq:=PermissionJetInverseLength.padded x n w ell law
  apply unit.mul_left_cancel
  rw [Ring.mul_inverse_cancel _ unit,show inverseWord (n+1) w ell x=PermissionCoordinateUnit.inverse x n w ell from eq]
  exact law
end Paper7.NativeDfsRing
#print axioms Paper7.NativeDfsRing.inverted
#print axioms Paper7.NativeDfsRing.actual_inverse
