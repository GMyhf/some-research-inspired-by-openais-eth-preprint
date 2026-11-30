import Paper7.DenseIndexedBitCost

/-! The low quotient window starts at the public offset in the physical
creation-time word. For every valid index, the source bank contains the
exact p bits at offset p*i that the indexed execution reads. -/
noncomputable section
namespace Paper7.DenseIndexed
open DenseMarginalFile ProductContraction FinitePrecision
open NativeDfsControl NativeDfsControl.Files MainUniform
open scoped BigOperators

theorem window (p b r : ℕ) (fit : b+r≤p) (z : ℤ) :
    ((scalar p z).drop b).take r=scalar r (divided p b z) := by
  let n:=(z : Word p).val
  let t:=p-(b+r)
  let lo:=BitStream.low b n []
  let mid:=BitStream.low r (n/2^b) []
  let hi:=BitStream.low t (n/2^b/2^r) []
  have all_ : scalar p z=lo++(mid++hi) := by
    change BitStream.low p n []=_
    have eq_:p=b+(r+t):=by dsimp [t];omega
    conv_lhs=>rw [eq_,NativeBinaryGeometrySplit.low_split,NativeBinaryGeometrySplit.low_split r]
  have size0 : lo.length=b:=by simp [lo,BitStream.low_length]
  have size1 : mid.length=r:=by simp [mid,BitStream.low_length]
  rw [all_,List.drop_left' size0,List.take_left' size1]
  change _=NativeBinary.encode r (((n : ℤ)/(2:ℤ)^b : ℤ) : Word r)
  rw [show (2:ℤ)^b=((2^b:ℕ):ℤ) by push_cast;rfl,← Int.natCast_ediv,Int.cast_natCast,NativeBinary.encode_cast]

theorem input_at (x : Request) (S : x.SideOf) (v : Fin S.vertices) (i : Fin (x.graph.colors^S.arity v)) :
    NativeBinary.encode x.r (source_ (S.convert x.r (divided x.graph.width x.inset)) v i)=
      ((scalar x.graph.width (S.value v (finFunctionFinEquiv.symm i))).drop x.inset).take x.r :=
  (window _ _ _ ((Nat.add_le_add_right (min_le_right ..) x.r).trans_eq x.reassemble) _).symm

end Paper7.DenseIndexed
#print axioms Paper7.DenseIndexed.window
#print axioms Paper7.DenseIndexed.input_at
