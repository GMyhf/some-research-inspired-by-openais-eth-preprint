import Paper7.NativePacketPrivateBits

/-! Reindex every actual free binary suffix by exactly the original
row guesses and threshold word, with no additional witness multiplicity. -/
namespace Paper7.NativePacketPrivateBits
attribute [local instance] Classical.propDecidable

theorem reindex (M h w N:ℕ) (len:N=M*h+w) (P:List Bool→Prop):
    Nat.card {x:Fin N→Bool//P (List.ofFn x)}=
      Nat.card {u:(Fin M→Fin h→Bool)×(Fin w→Bool)//P (List.ofFn (bits u.1 u.2))}:=by
  subst N
  let e:=equivalent M h w
  apply Nat.card_congr
  apply Equiv.subtypeEquiv e.symm
  intro x
  change P (List.ofFn x)↔P (List.ofFn (e (e.symm x)))
  rw [e.apply_symm_apply]

#print axioms reindex
end Paper7.NativePacketPrivateBits
