import Paper7.FourCloneMomentExtractTarget
import Paper7.FourCloneMomentIntegerMagnitude
import Paper7.FourCloneMomentGapBounds
import Paper7.FourCloneMomentGlobalMass
import Paper7.FourCloneMomentMomentBudget

/-! Clear the real odd denominators by integral arithmetic on
the eligible row list. The resulting integer is precisely the
first coefficient of the entire differentiated child product. -/
noncomputable section
namespace Paper7.FourCloneMoment.ProbeDerivative
open FinitePrecision NativeNetwork NativePackets NativeTiles ModeLabels NativeCauchy
  TrivSqZeroExt MarkedRows
open scoped Classical DualNumber BigOperators
variable {V:Type} [Fintype V] [DecidableEq V] (G:Finset (V×V)) (reg:∀v,GraphCutMoments.degree G v=3) (σ:V→Bool)
  {a B r n:ℕ} (F:Packing (CNF.network G reg ℚ σ) a B) (O:Ownership F 0 r) (s:Symbols B r)
  (live:0<a) (room:1<a) (pr:Printed O.tiles s) (sep:Routing.separate F)
  (k:Fin B) (u:Tile 0) (apart:src s k u≠dst s k u)
abbrev U {P:Layout a B} (L:TileMap P 0 r) (s:Symbols B r) (live:0<a) (k:Fin B) (u:Tile 0) (b:ℕ):=denominator L s live k u b
abbrev Drow {P:Layout a B} (L:TileMap P 0 r) (s:Symbols B r) (live:0<a) (k:Fin B) (u:Tile 0) (i:rows_ L s k u):=gapNat L s live k u i
abbrev Trow (i:rows_ O.tiles s k u):=differentiated G reg σ F O s (dst s k u) k i
def rowAmount (b:ℕ) (i:rows_ O.tiles s k u):ℕ:=
  (U O.tiles s live k u b/(Drow O.tiles s live k u i)^(b+1))*(Kernel.binomial a).natAbs*(2^(a+1))*2^b*MarkedRows.magnitude (Trow G reg σ F O s k u i)
def cleared (b:ℕ):ℕ:=(∑i,rowAmount G reg σ F O s live k u b i)*
  (CNF.momentNat G reg σ F O s k u b*∏h∈(Finset.univ.erase (dst s k u)).erase (src s k u),CNF.baseNat G reg σ F O h)
include room pr sep apart in
theorem row_value (b:ℕ) (i:rows_ O.tiles s k u):
    (rowAmount G reg σ F O s live k u b i:ℚ)=(U O.tiles s live k u b:ℚ)*weight O.tiles s live k u b i*Trow G reg σ F O s k u i:=by
  let d:=Drow O.tiles s live k u i;let den:=U O.tiles s live k u b;let T:=Trow G reg σ F O s k u i
  have dvd_:d^(b+1)∣den:=ClearedSize.clears (gapNat O.tiles s live k u) b i
  have split:(den/d^(b+1))*d^(b+1)=den:=Nat.div_mul_cancel dvd_
  have d_:0<d:=(gap_real O.tiles s live room pr k u apart i).2.1
  have nn:(d:ℚ)≠0:=by exact_mod_cast d_.ne'
  have true_:T= -(MarkedRows.magnitude T:ℚ):=(magnitude_real G reg σ F O s live pr _ sep k i).1
  have c_:((Kernel.binomial a).natAbs:ℚ)= -(Kernel.binomial a:ℚ):=by
    have hz:((Kernel.binomial a).natAbs:ℤ)= -Kernel.binomial a:=(Int.natCast_natAbs _).trans (abs_of_neg (Kernel.binomial_sign a))
    exact (Int.cast_natCast _).symm.trans ((congrArg (fun v:ℤ=>(v:ℚ)) hz).trans (Int.cast_neg _))
  have ratGap:((rowGap O.tiles live k (dst s k u) i u:ℤ):ℚ)=(d:ℚ):=by exact_mod_cast (gap_real O.tiles s live room pr k u apart i).1.symm
  change ((den/d^(b+1)*(Kernel.binomial a).natAbs*2^(a+1)*2^b*MarkedRows.magnitude T:ℕ):ℚ)=
    (den:ℚ)*scalar a b _*T
  conv_rhs => rw [true_]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,c_,scalar,ratGap]
  have nonzero:(d:ℚ)^(b+1)≠0:=pow_ne_zero _ nn
  have q:((den/d^(b+1):ℕ):ℚ)*(d:ℚ)^(b+1)=(den:ℚ):=by exact_mod_cast split
  conv_rhs => rw [←q]
  field_simp
include room pr sep apart in
theorem exact_integer (b:Fin n):
    (cleared G reg σ F O s live k u b.val:ℚ)=
      (U O.tiles s live k u b.val:ℚ)*(∏g,child (A G reg σ F) (C G reg σ F O) s live k u b ε g).snd:=by
  rw [concrete G reg σ F O s live pr sep room k u b apart,snd_inr,cleared,Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,Nat.cast_sum]
  have rows:(∑i,(rowAmount G reg σ F O s live k u b.val i:ℚ))=(U O.tiles s live k u b.val:ℚ)*target G reg σ F O s live k u b.val:=by
    unfold target;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    exact (row_value G reg σ F O s live room pr sep k u apart b.val i).trans (mul_assoc ..)
  rw [rows];ring
end Paper7.FourCloneMoment.ProbeDerivative
#print axioms Paper7.FourCloneMoment.ProbeDerivative.exact_integer
