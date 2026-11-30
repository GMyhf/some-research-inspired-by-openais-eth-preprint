import Paper7.NativeJetStoreFrame
import Paper7.AlgebraPermissionJetInversePrint
import Paper7.AlgebraPermissionJetRingOne

/-! An element congruent to one modulo two has a physical Newton
inverse from the internally generated unit. This covers the original
odd denominators and every odd-gap-plus-even-slope factor. -/
namespace Paper7.NativeJetOddInverse
open NativeBinary WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
  FinitePrecision PermissionJetRingRegisters PermissionJetProductCell Polynomial
open scoped Polynomial

theorem inverse_one {R:Type} [CommRing R] (w:ℕ) (x:R) (two:(2:R)^w=0) (odd_:(2:R)∣1-x):
    PermissionCoordinateUnit.lift x w 1=Ring.inverse x:=by
  obtain ⟨y,hy⟩:=odd_
  have nil:(1-x)^w=0:=by rw [hy,mul_pow,two,zero_mul]
  have gone:(1-x)^(2^w)=0:=pow_eq_zero_of_le (Nat.le_of_lt Nat.lt_two_pow_self) nil
  have residual:=PermissionCoordinateUnit.residual x 1 w
  rw [mul_one,gone] at residual
  have result_:x*PermissionCoordinateUnit.lift x w 1=1:=(sub_eq_zero.mp residual).symm
  have unit:IsUnit x:=isUnit_of_mul_eq_one _ _ result_
  exact unit.mul_left_cancel (result_.trans (Ring.mul_inverse_cancel _ unit).symm)

theorem two_zero (f:TruncatedProbeMenu.Base[X]) (w ell:ℕ):(2:AlgebraWord f w ell)^w=0:=by
  have eq:=congrArg (AdjoinRoot.of ((Polynomial.X:(NativeWords.Word (AdjoinRoot f) w)[X])^ell))
    (NativeWords.two_zero (AdjoinRoot f) w)
  simpa only [map_pow,map_ofNat,map_zero] using eq

def unitBase (w cap:ℕ):ℕ:=cap+1+w
def resultBase (w ell e cap:ℕ):ℕ:=PermissionJetInverseLoop.pos true w ell e (unitBase w cap) w
def code (w ell e a t d cap:ℕ):List Row:=
  PermissionJetSeedFile.full w (ell*e) (cap+1) (unitBase w cap)++
    PermissionJetInverseLoop.file true w ell e a t (unitBase w cap) w++
      copyRows (NativeJetStore.size w ell e) (resultBase w ell e cap) d

theorem inverted (f:TruncatedProbeMenu.Base[X]) (hm:f.Monic) {n:ℕ} (degree:f.natDegree=n+1)
    {w ell:ℕ} (m:ℤ→Bool) (a t d cap:ℕ) (x:AlgebraWord f w ell)
    (ha:a+NativeJetStore.size w ell (n+1)≤cap+1)
    (ht:t+w*((n+1)*(n+1)*(n+1))≤cap+1)
    (hd:d+NativeJetStore.size w ell (n+1)≤cap+1)
    (ax:rep f hm degree m a x) (tc:tableHolds m (n+1) t (table (n:=n) f w))
    (odd_:(2:AlgebraWord f w ell)∣1-x):
    let out:=rows 0 m (code w ell (n+1) a t d cap)
    (∀j:ℕ,j≤cap → (j<d ∨ d+NativeJetStore.size w ell (n+1)≤j) → out j=m j) ∧
      rep f hm degree out d (Ring.inverse x):=by
  let e:=n+1;let u:=unitBase w cap
  have low:cap+1≤u:=Nat.le_add_right _ _
  let mid:=rows 0 m (PermissionJetSeedFile.full w (ell*e) (cap+1) u)
  have first:=PermissionJetRingOne.initialized f hm degree w ell (cap+1) u m le_rfl
  have live:=PermissionJetRingRegisters.unchanged f hm degree x first.1 ha ax
  have table_:=table_keep _ m mid first.1 ht tc
  have next_:=PermissionJetInverseLoop.run_ f hm degree true mid a t u w x 1
    (ha.trans low) (ht.trans low) live first.2 table_
  dsimp only at next_
  rw [PermissionJetInverseLoop.lifted,inverse_one w x (two_zero f w ell) odd_] at next_
  have dest:d+NativeJetStore.size w ell e≤resultBase w ell e cap:=
    (hd.trans low).trans (Nat.le_add_right _ _)
  dsimp only;simp only [code,rows_append]
  refine ⟨?_,NativeJetStore.copied f hm degree _ _ d _ (Or.inr dest) next_.2⟩
  intro j hj away
  exact ((copy_other _ _ _ j _ away).trans (next_.1 j (by omega))).trans (first.1 j (by omega))

def unitT (w cap:Term k):Term k:=(cap.plus (.constant 1)).plus w
def resultT (w ell e cap:Term k):Term k:=PermissionJetInversePrint.posT true w ell e (unitT w cap) w
def codeT (w ell e a t d cap:Term k):Family k:=
  .seq (.seq (PermissionJetSeedFile.fullT w (ell.times e) (cap.plus (.constant 1)) (unitT w cap))
    (PermissionJetInversePrint.fileT true w ell e a t (unitT w cap) w))
      (copyTemplate (NativeJetStore.sizeT w ell e) (resultT w ell e cap) d)

theorem printed (w ell e a t d cap:Term k) (v:Fin k→ℕ):
    (codeT w ell e a t d cap).rows v=
      code (w.eval v) (ell.eval v) (e.eval v) (a.eval v) (t.eval v) (d.eval v) (cap.eval v):=by
  simp only [codeT,Family.rows,PermissionJetSeedFile.printed,PermissionJetInversePrint.file_rows,
    copy_template,unitT,resultT,PermissionJetInversePrint.posT,PermissionJetInversePrint.sizeT,
    NativeJetStore.sizeT,Term.plus,Term.times_value,Term.eval,Bin.eval,code,unitBase,resultBase,
    PermissionJetInverseLoop.pos,PermissionJetSeedRound.size,NativeJetStore.size]

#print axioms inverted
#print axioms printed
end Paper7.NativeJetOddInverse
