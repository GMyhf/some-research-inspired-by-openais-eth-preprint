import Paper7.FourCloneMomentMarginalNumbers

/-! The rational ratio for a differentiated physical row has an exact
integer implementation. Both original marked sums and the ordinary
group baseline are obtained from bounded-degree word computations. -/
noncomputable section
namespace Paper7.FourCloneMoment.MarkedRows
open NativeNetwork NativePackets NativeTiles ModeLabels FinitePrecision DenseIndexed Arithmetic
open scoped BigOperators Classical
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3)
  (σ:V→Bool) {a B r:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r)
  (s:Symbols B r) (live:0<a) (pr:Printed O.tiles s) (g:Fin r) (sep:Routing.separate F)
  (miss:∀v,¬Routing.last_ F (CNF.pinWire G v)) (p:ℕ)
set_option maxHeartbeats 65000
attribute [local irreducible] CNF.baseCode mappedCode CNF.baseNat digitMoment differentiated
def magnitudeCode (h:ℕ) (k:Fin B) (i:Fin (O.tiles.rows k g)):Paid ℕ:=
  let e:=wire G reg σ F O g k i
  let z:=CNF.baseCode G reg σ F O g p
  let u:=mappedCode G reg σ F O g p e
  let v:=mappedCode G reg σ F O g p (e.1,!e.2)
  ⟨fromThree h z.val.val u.val.val v.val.val,z.ops+u.ops+v.ops+7⟩
include miss pr sep live in
theorem magnitude_value (height:CNF.baseNat G reg σ F O g<2^p) (k:Fin B) (i:Fin (O.tiles.rows k g)):
    (magnitudeCode G reg σ F O g p (Kernel.binomial a).natAbs k i).val=MarkedRows.magnitude (differentiated G reg σ F O s g k i):=by
  let e:=wire G reg σ F O g k i;let h:=(Kernel.binomial a).natAbs
  let Z:=CNF.baseNat G reg σ F O g;let d:=digitMoment G reg σ F O g
  let T:=differentiated G reg σ F O s g k i
  have z: (CNF.baseCode G reg σ F O g p).val.val=Z:=
    (congrArg (fun w:Word p=>w.val) (CNF.base_val G reg σ F O g p)).trans ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt height))
  have d1:=exact_digit G reg σ F O g miss p e (O.row_in k g i) height
  have d2:=exact_digit G reg σ F O g miss p (e.1,!e.2) (O.row_in k g i) height
  change fromThree h (CNF.baseCode G reg σ F O g p).val.val (mappedCode G reg σ F O g p e).val.val
    (mappedCode G reg σ F O g p (e.1,!e.2)).val.val=MarkedRows.magnitude T
  rw [z,d1,d2]
  apply quotient_three
  have t:= (magnitude_real G reg σ F O s live pr g sep k i).1
  have val:=evaluated G reg σ F O s live pr g sep k i
  have cc:(h:ℚ)= -c a:=by
    have hz:((Kernel.binomial a).natAbs:ℤ)= -Kernel.binomial a:=(Int.natCast_natAbs _).trans (abs_of_neg (Kernel.binomial_sign a))
    exact (Int.cast_natCast _).symm.trans ((congrArg (fun v:ℤ=>(v:ℚ)) hz).trans (Int.cast_neg _))
  change T= -(MarkedRows.magnitude T:ℚ) at t
  rw [←t,cc,show (1:ℚ)+ -c a=1-c a by ring]
  exact val
theorem magnitude_price (h:ℕ) (k:Fin B) (i:Fin (O.tiles.rows k g)):
    (magnitudeCode G reg σ F O g p h k i).ops≤1+(Fintype.card (CNF.Wire G))*114690+
      2*marginalOps (Fintype.card (CNF.Wire G)) (2^a) B+7:=by
  let e:=wire G reg σ F O g k i
  have z:=CNF.base_ops G reg σ F O g p
  have u:=price G reg σ F O g p e
  have v:=price G reg σ F O g p (e.1,!e.2)
  change (CNF.baseCode G reg σ F O g p).ops+(mappedCode G reg σ F O g p e).ops+(mappedCode G reg σ F O g p (e.1,!e.2)).ops+7≤_
  omega
end Paper7.FourCloneMoment.MarkedRows
#print axioms Paper7.FourCloneMoment.MarkedRows.magnitude_value
#print axioms Paper7.FourCloneMoment.MarkedRows.magnitude_price
